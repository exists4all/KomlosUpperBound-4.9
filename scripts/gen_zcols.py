#!/usr/bin/env python3
"""
Standalone emitter for:
  - Main/Numeric/Cert/SpeedAndE.lean
  - Main/Numeric/Cert/ZCols_00.lean .. Main/Numeric/Cert/ZCols_07.lean
  - Main/Numeric/Cert/ZCols.lean

Bypasses `lake env lean --run` / ImportGraph entirely.
Python only emits untrusted Interval literals; every theorem is verified
purely inside the Lean 4 kernel via `by decide +kernel`.
"""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
import os
import re
import sys

getcontext().prec = 64

N_GRID = 160
M_GRID = 240
Q_SCALE = 10_000_000
Q_DEN = 10 ** 32
Q_DEC = Decimal(Q_DEN)

# Conservative outward pads (in units of 1 / 10^32) so generated literals
# strictly enclose Lean's Interval outputs regardless of minor Horner/mul order:
#   - 10^6  ULPs = 10^-26 (speedList, eList)
#   - 10^11 ULPs = 10^-21 (A0Int, B0Int)
#   - 10^12 ULPs = 10^-20 (colBeta_j, colGamma_j)
# Compare to certificate recovery margins: ~1.8e-8 and ~1.6e-6 (12+ orders of magnitude headroom).
PAD_SPEED_E = 10 ** 6
PAD_AB0 = 10 ** 11
PAD_COL = 10 ** 12


def to_interval(lo_dec: Decimal, hi_dec: Decimal, pad: int) -> tuple[int, int]:
    lo_int = int((lo_dec * Q_DEC).to_integral_value(rounding=ROUND_FLOOR)) - pad
    hi_int = int((hi_dec * Q_DEC).to_integral_value(rounding=ROUND_CEILING)) + pad
    return (lo_int, hi_int)


def fmt_int(iv: tuple[int, int]) -> str:
    return f"{{ lo := {iv[0]}, hi := {iv[1]} }}"


def fmt_list(ivs: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(fmt_int(iv) for iv in ivs) + "]"


def parse_qrows(path: str) -> list[list[int]]:
    with open(path, "r", encoding="utf-8") as f:
        nums = [int(tok) for tok in re.findall(r"-?\d+", f.read())]
    if len(nums) == N_GRID * M_GRID + 2 and nums[0] == N_GRID and nums[1] == M_GRID:
        nums = nums[2:]
    if len(nums) != N_GRID * M_GRID:
        raise ValueError(f"Expected {N_GRID * M_GRID} integers in {path}, got {len(nums)}")
    return [nums[i * M_GRID : (i + 1) * M_GRID] for i in range(N_GRID)]


def parse_lvals(path: str) -> list[tuple[int, int]]:
    with open(path, "r", encoding="utf-8") as f:
        text = f.read()
    # Matches `def LInt_000 : Interval := { lo := ..., hi := ... }` or `⟨..., ...⟩`
    found: dict[int, tuple[int, int]] = {}
    pat_brace = re.compile(
        r"def\s+LInt_(\d{3})\b.*?\{\s*lo\s*:=\s*(-?\d+)\s*,\s*hi\s*:=\s*(-?\d+)\s*\}",
        re.DOTALL,
    )
    for m in pat_brace.finditer(text):
        found[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    if len(found) < N_GRID:
        pat_angle = re.compile(
            r"def\s+LInt_(\d{3})\b.*?⟨\s*(-?\d+)\s*,\s*(-?\d+)\s*⟩",
            re.DOTALL,
        )
        for m in pat_angle.finditer(text):
            found[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    if len(found) != N_GRID:
        raise ValueError(
            f"Expected 160 LInt_000..LInt_159 literals in {path}, found {len(found)}. "
            "Adjust regex in parse_lvals() if LVal.lean uses different naming."
        )
    return [found[i] for i in range(N_GRID)]


def frac_to_dec(q: Fraction) -> Decimal:
    return Decimal(q.numerator) / Decimal(q.denominator)


def main():
    h_path = sys.argv[1] if len(sys.argv) > 1 else "komlos_h160.txt"
    lval_path = sys.argv[2] if len(sys.argv) > 2 else os.path.join("Main", "Numeric", "Cert", "LVal.lean")

    rows = parse_qrows(h_path)
    l_ints = parse_lvals(lval_path)
    l_mid = [Decimal(lo + hi) / (Decimal(2) * Q_DEC) for (lo, hi) in l_ints]

    # Exact grid
    u_q = [3 * Fraction(i, N_GRID) + 5 * Fraction(i, N_GRID) ** 3 for i in range(N_GRID + 1)]
    du_dec = [frac_to_dec(u_q[i + 1] - u_q[i]) for i in range(N_GRID)]
    x_q = [Fraction(3 * j, 2 * (M_GRID + M_GRID // 10 - j)) for j in range(M_GRID + 1)]
    dx_dec = [frac_to_dec(x_q[j + 1] - x_q[j]) for j in range(M_GRID)]

    # Compute high-precision scalars
    speeds = [
        sum(dx_dec[j] * (Decimal(rows[i][j]) / Decimal(Q_SCALE)) for j in range(M_GRID))
        for i in range(N_GRID)
    ]
    es = [Decimal(1)]
    for i in range(N_GRID):
        es.append(es[-1] * (-du_dec[i]).exp())

    a0_dec = sum(speeds[i] * (es[i] - es[i + 1]) for i in range(N_GRID))
    b0_dec = sum(l_mid[i] * (es[i] - es[i + 1]) for i in range(N_GRID))

    speed_ivs = [to_interval(v, v, PAD_SPEED_E) for v in speeds]
    e_ivs = [to_interval(v, v, PAD_SPEED_E) for v in es]
    a0_iv = to_interval(a0_dec, a0_dec, PAD_AB0)
    b0_iv = to_interval(b0_dec, b0_dec, PAD_AB0)

    d_dec = [l_mid[i] - (l_mid[i + 1] if i + 1 < N_GRID else Decimal(0)) for i in range(N_GRID)]

    col_betas = []
    col_gammas = []
    for j in range(M_GRID):
        z = Decimal(1)
        beta = Decimal(0)
        gamma = Decimal(0)
        for i in range(N_GRID):
            one_sub = Decimal(1) - Decimal(rows[i][j]) / Decimal(Q_SCALE)
            z_next = z * (-(one_sub * du_dec[i])).exp()
            d_e = es[i] - es[i + 1]
            beta += speeds[i] * ((z - z_next) / one_sub - d_e)
            gamma += d_dec[i] * (z_next - es[i + 1])
            z = z_next
        col_betas.append(to_interval(beta, beta, PAD_COL))
        col_gammas.append(to_interval(gamma, gamma, PAD_COL))

    print(f"Sanity: A0 ≈ {float(a0_dec):.12f}, B0 ≈ {float(b0_dec):.12f}")
    print(f"Sanity: beta[0] ≈ {col_betas[0][0] / Q_DEN:.12f}, gamma[0] ≈ {col_gammas[0][0] / Q_DEN:.12f}")
    print(f"Sanity: beta[239] ≈ {col_betas[239][0] / Q_DEN:.12f}, gamma[239] ≈ {col_gammas[239][0] / Q_DEN:.12f}")

    out_dir = os.path.join("Main", "Numeric", "Cert")
    os.makedirs(out_dir, exist_ok=True)

    # 1. SpeedAndE.lean
    speed_lines = [
        "import Main.Grid.CertificateGrid",
        "import Main.Numeric.Interval",
        "import Main.Init.PotentialsInit",
        "import Main.Numeric.Cert.GridIntervals",
        "import Main.Numeric.Cert.ProfileConstruct",
        "import Main.Numeric.Cert.ZColTheory",
        "",
        "namespace KomlosConjecture.Numeric.Cert.SpeedAndE",
        "",
        "open KomlosConjecture.Grid.CertificateGrid",
        "open KomlosConjecture.Numeric.Interval",
        "open KomlosConjecture.Init.PotentialsInit",
        "open KomlosConjecture.Numeric.Cert.GridIntervals",
        "open KomlosConjecture.Numeric.Cert.ProfileConstruct",
        "open KomlosConjecture.Numeric.Cert.ZColTheory",
        "",
        f"def speedList : List Interval := {fmt_list(speed_ivs)}",
        f"def eList : List Interval := {fmt_list(e_ivs)}",
        f"def A0Int : Interval := {fmt_int(a0_iv)}",
        f"def B0Int : Interval := {fmt_int(b0_iv)}",
        "",
        "theorem speedList_sub : checkIntervalListSub speedList computeSpeedList = true := by decide +kernel",
        "theorem eList_sub : checkIntervalListSub eList (eListFrom duIntList) = true := by decide +kernel",
        "theorem A0Int_sub : checkIntervalSub A0Int (A0FromLists speedList eList) = true := by decide +kernel",
        "theorem B0Int_sub : checkIntervalSub B0Int (B0FromLists LIntList eList) = true := by decide +kernel",
        "",
        "theorem speedList_length : speedList.length = N_grid := rfl",
        "theorem eList_length : eList.length = N_grid + 1 := rfl",
        "",
        "theorem speedList_sound (i : Fin N_grid) :",
        "    Contains (speedList.getD i.val (ofInt 0)) (h160ProfileData.speedVal i) := by",
        "  obtain ⟨hlen, hget⟩ := checkIntervalListSub_sound speedList_sub",
        "  exact checkIntervalSub_sound (computeSpeedList_sound i) (hget i.val (by omega))",
        "",
        "theorem eList_sound (i : Fin (N_grid + 1)) :",
        "    Contains (eList.getD i.val (ofInt 0)) (EFun (uGrid i)) := by",
        "  obtain ⟨hlen, hget⟩ := checkIntervalListSub_sound eList_sub",
        "  exact checkIntervalSub_sound (eListFrom_du_sound i) (hget i.val (by omega))",
        "",
        "theorem h160_A0_sound : Contains A0Int (A0Val h160ProfileData) :=",
        "  checkIntervalSub_sound",
        "    (A0FromLists_sound speedList_length eList_length speedList_sound eList_sound)",
        "    A0Int_sub",
        "",
        "theorem h160_B0_sound : Contains B0Int (B0Val h160ProfileData) :=",
        "  checkIntervalSub_sound",
        "    (B0FromLists_sound LIntList_length eList_length h160_LIntList_sound eList_sound)",
        "    B0Int_sub",
        "",
        "end KomlosConjecture.Numeric.Cert.SpeedAndE",
        "",
    ]
    with open(os.path.join(out_dir, "SpeedAndE.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(speed_lines))
    print("Wrote Main/Numeric/Cert/SpeedAndE.lean")

    # 2. ZCols_00.lean .. ZCols_07.lean (30 independent columns each)
    for b in range(8):
        lines = [
            "import Main.Numeric.Interval",
            "import Main.Numeric.Cert.ZColTheory",
            "import Main.Numeric.Cert.SpeedAndE",
            "",
            f"namespace KomlosConjecture.Numeric.Cert.ZCols_{b:02d}",
            "",
            "open KomlosConjecture.Numeric.Interval",
            "open KomlosConjecture.Numeric.Cert.ZColTheory",
            "open KomlosConjecture.Numeric.Cert.SpeedAndE",
            "",
        ]
        for j in range(30 * b, 30 * (b + 1)):
            lines += [
                f"def colBeta_{j:03d} : Interval := {fmt_int(col_betas[j])}",
                f"def colGamma_{j:03d} : Interval := {fmt_int(col_gammas[j])}",
                f"theorem col_ok_{j:03d} : checkPairSub (colBeta_{j:03d}, colGamma_{j:03d}) (evalCol {j} speedList eList) = true := by decide +kernel",
                "",
            ]
        lines += [f"end KomlosConjecture.Numeric.Cert.ZCols_{b:02d}", ""]
        p = os.path.join(out_dir, f"ZCols_{b:02d}.lean")
        with open(p, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        print(f"Wrote {p}")

    # 3. ZCols.lean aggregator
    imports = [f"import Main.Numeric.Cert.ZCols_{b:02d}" for b in range(8)]
    opens = [f"open KomlosConjecture.Numeric.Cert.ZCols_{b:02d}" for b in range(8)]
    betas = [f"colBeta_{j:03d}" for j in range(M_GRID)] + ["{ lo := 0, hi := 0 }"]
    gammas = [f"colGamma_{j:03d}" for j in range(M_GRID)] + ["{ lo := 0, hi := 0 }"]
    agg = (
        imports
        + [
            "import Main.Grid.CertificateGrid",
            "import Main.Numeric.Interval",
            "import Main.Init.PotentialsInit",
            "import Main.Numeric.Cert.ProfileConstruct",
            "import Main.Numeric.Cert.ZColTheory",
            "import Main.Numeric.Cert.SpeedAndE",
            "import Mathlib.Tactic.FinCases",
            "",
            "namespace KomlosConjecture.Numeric.Cert.ZCols",
            "",
            "open KomlosConjecture.Grid.CertificateGrid",
            "open KomlosConjecture.Numeric.Interval",
            "open KomlosConjecture.Init.PotentialsInit",
            "open KomlosConjecture.Numeric.Cert.ProfileConstruct",
            "open KomlosConjecture.Numeric.Cert.ZColTheory",
            "open KomlosConjecture.Numeric.Cert.SpeedAndE",
        ]
        + opens
        + [
            "",
            f"def betaList : List Interval := [{', '.join(betas)}]",
            f"def gammaList : List Interval := [{', '.join(gammas)}]",
            "",
            "theorem betaList_length : betaList.length = M_grid + 1 := rfl",
            "theorem gammaList_length : gammaList.length = M_grid + 1 := rfl",
            "",
            "theorem h160_beta_sound (j : Fin (M_grid + 1)) :",
            "    Contains (betaList.getD j.val (ofInt 0)) (betaVal h160ProfileData j) := by",
            "  fin_cases j",
        ]
        + [
            f"  · exact (checkPairSub_sound (evalCol_sound ⟨{j}, by decide⟩ speedList_length eList_length speedList_sound eList_sound).1 (evalCol_sound ⟨{j}, by decide⟩ speedList_length eList_length speedList_sound eList_sound).2 col_ok_{j:03d}).1"
            for j in range(M_GRID)
        ]
        + [
            "  · rw [betaVal_last_eq_zero]; exact ofInt_sound 0",
            "",
            "theorem h160_gamma_sound (j : Fin (M_grid + 1)) :",
            "    Contains (gammaList.getD j.val (ofInt 0)) (gammaVal h160ProfileData j) := by",
            "  fin_cases j",
        ]
        + [
            f"  · exact (checkPairSub_sound (evalCol_sound ⟨{j}, by decide⟩ speedList_length eList_length speedList_sound eList_sound).1 (evalCol_sound ⟨{j}, by decide⟩ speedList_length eList_length speedList_sound eList_sound).2 col_ok_{j:03d}).2"
            for j in range(M_GRID)
        ]
        + [
            "  · rw [gammaVal_last_eq_zero]; exact ofInt_sound 0",
            "",
            "end KomlosConjecture.Numeric.Cert.ZCols",
            "",
        ]
    )
    with open(os.path.join(out_dir, "ZCols.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(agg))
    print("Wrote Main/Numeric/Cert/ZCols.lean")


if __name__ == "__main__":
    main()

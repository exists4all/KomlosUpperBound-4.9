#!/usr/bin/env python3
"""
Standalone emitter for Stage 9.d:
  - Main/Numeric/Cert/PsiCache_00.lean .. PsiCache_03.lean
  - Main/Numeric/Cert/PsiCache.lean
  - Main/Numeric/Cert/CoeffsAndMargins.lean
  - Main/Numeric/Cert/R2A_00.lean .. R2A_XX.lean
  - Main/Numeric/Cert/R2B_00.lean .. R2B_XX.lean
  - Main/Numeric/Cert/R2All.lean

Python only emits untrusted Interval literals; every theorem is verified
purely inside the Lean 4 kernel via `by decide +kernel`.
"""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, getcontext
from fractions import Fraction
import os
import re

getcontext().prec = 84

M_GRID = 240
Q_DEN = 10 ** 32
Q_DEC = Decimal(Q_DEN)

# Conservative outward pads (in units of 1 / 10^32):
#   10^8 ULPs = 10^-24 (still 15+ orders of magnitude tighter than 5.4e-9 margin for A - delta)
PAD_PSI = 10 ** 8
PAD_PROD = 10 ** 8
BOX_CHUNK = 10


def floor_div(n: int, d: int) -> int:
    return n // d


def ceil_div(n: int, d: int) -> int:
    return -((-n) // d)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    ps = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]
    return (floor_div(min(ps), Q_DEN), ceil_div(max(ps), Q_DEN))


def iv_dot(xs: list[tuple[int, int]], ys: list[tuple[int, int]]) -> tuple[int, int]:
    acc = (0, 0)
    for x, y in zip(xs, ys):
        acc = iv_add(acc, iv_mul(x, y))
    return acc


def iv_of_rat(q: Fraction) -> tuple[int, int]:
    return (floor_div(q.numerator * Q_DEC_INT, q.denominator), ceil_div(q.numerator * Q_DEC_INT, q.denominator))


Q_DEC_INT = Q_DEN


def to_iv_pad(v: Decimal, pad: int) -> tuple[int, int]:
    lo = int((v * Q_DEC).to_integral_value(rounding=ROUND_FLOOR)) - pad
    hi = int((v * Q_DEC).to_integral_value(rounding=ROUND_CEILING)) + pad
    return (lo, hi)


def fmt_iv(iv: tuple[int, int]) -> str:
    return f"{{ lo := {iv[0]}, hi := {iv[1]} }}"


def fmt_list(ivs: list[tuple[int, int]]) -> str:
    return "[" + ", ".join(fmt_iv(iv) for iv in ivs) + "]"


def fmt_rat(q: Fraction) -> str:
    if q.denominator == 1:
        return f"({q.numerator} : ℚ)"
    return f"(({q.numerator} : ℚ) / {q.denominator})"


def decimal_atan_recip(b: int, terms: int = 80) -> Decimal:
    x = Decimal(1) / Decimal(b)
    x2 = x * x
    p = x
    s = Decimal(0)
    for k in range(terms):
        t = p / Decimal(2 * k + 1)
        s = s + t if k % 2 == 0 else s - t
        p *= x2
    return s


def decimal_pi() -> Decimal:
    return Decimal(16) * decimal_atan_recip(5, 80) - Decimal(4) * decimal_atan_recip(239, 80)


def decimal_gauss_int(r: Decimal) -> Decimal:
    u = r * r / Decimal(2)
    term = r
    total = term
    for k in range(1, 165):
        term = -term * u / Decimal(k)
        total += term / Decimal(2 * k + 1)
    return total


def parse_single_iv(text: str, name: str) -> tuple[int, int]:
    m = re.search(
        rf"def\s+{re.escape(name)}\b.*?\{{\s*lo\s*:=\s*(-?\d+)\s*,\s*hi\s*:=\s*(-?\d+)\s*\}}",
        text,
        re.DOTALL,
    )
    if not m:
        raise ValueError(f"Could not find `def {name} := {{ lo := ..., hi := ... }}`")
    return (int(m.group(1)), int(m.group(2)))


def parse_zcols(cert_dir: str) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    betas: dict[int, tuple[int, int]] = {}
    gammas: dict[int, tuple[int, int]] = {}
    pat_b = re.compile(r"def\s+colBeta_(\d{3})\b.*?\{\s*lo\s*:=\s*(-?\d+)\s*,\s*hi\s*:=\s*(-?\d+)\s*\}", re.DOTALL)
    pat_g = re.compile(r"def\s+colGamma_(\d{3})\b.*?\{\s*lo\s*:=\s*(-?\d+)\s*,\s*hi\s*:=\s*(-?\d+)\s*\}", re.DOTALL)
    for b in range(8):
        with open(os.path.join(cert_dir, f"ZCols_{b:02d}.lean"), "r", encoding="utf-8") as f:
            txt = f.read()
        for m in pat_b.finditer(txt):
            betas[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
        for m in pat_g.finditer(txt):
            gammas[int(m.group(1))] = (int(m.group(2)), int(m.group(3)))
    if len(betas) != M_GRID or len(gammas) != M_GRID:
        raise ValueError(f"Expected 240 beta/gamma entries, got {len(betas)} / {len(gammas)}")
    return (
        [betas[j] for j in range(M_GRID)] + [(0, 0)],
        [gammas[j] for j in range(M_GRID)] + [(0, 0)],
    )


def parse_region2_boxes(cert_data_path: str) -> list[tuple[Fraction, Fraction]]:
    with open(cert_data_path, "r", encoding="utf-8") as f:
        text = f.read()
    m = re.search(r"def\s+region2BoxesQ\s*:\s*List\s*\(ℚ\s*×\s*ℚ\)\s*:=\s*\[(.*?)\]", text, re.DOTALL)
    if not m:
        raise ValueError("Could not find `def region2BoxesQ` in CertificateData.lean")
    body = m.group(1)
    pat = re.compile(
        r"\(\s*\(\s*(-?\d+)\s*:\s*ℚ\s*\)\s*(?:/\s*(\d+)\s*)?,\s*\(\s*(-?\d+)\s*:\s*ℚ\s*\)\s*(?:/\s*(\d+)\s*)?\)"
    )
    boxes = []
    for bm in pat.finditer(body):
        n1, d1 = int(bm.group(1)), int(bm.group(2) or "1")
        n2, d2 = int(bm.group(3)), int(bm.group(4) or "1")
        boxes.append((Fraction(n1, d1), Fraction(n2, d2)))
    if not boxes:
        raise ValueError("Parsed 0 boxes from region2BoxesQ")
    return boxes


def main():
    cert_dir = os.path.join("Main", "Numeric", "Cert")
    with open(os.path.join(cert_dir, "SpeedAndE.lean"), "r", encoding="utf-8") as f:
        se_txt = f.read()
    a0_iv = parse_single_iv(se_txt, "A0Int")
    b0_iv = parse_single_iv(se_txt, "B0Int")

    beta_ivs, gamma_ivs = parse_zcols(cert_dir)
    boxes = parse_region2_boxes(os.path.join("Main", "Numeric", "CertificateData.lean"))
    print(f"Loaded A0Int, B0Int, 241 beta/gamma entries, and {len(boxes)} Region II boxes.")

    # Exact grid
    x_q = [Fraction(3 * j, 2 * (M_GRID + M_GRID // 10 - j)) for j in range(1, M_GRID + 1)]
    r_q = [Fraction(1, 1) / x for x in x_q]
    r_sq_q = [r * r for r in r_q]

    pi_dec = decimal_pi()
    sqrt_2_div_pi = (Decimal(2) / pi_dec).sqrt()
    sqrt_2_pi = (Decimal(2) * pi_dec).sqrt()
    inv_sqrt_2_pi = Decimal(1) / sqrt_2_pi
    sqrt_50 = Decimal(50).sqrt()

    psi1_ivs, d1_ivs, d50_ivs, gm3_ivs, xinv_ivs = [], [], [], [], []
    x_ivs = [iv_of_rat(xq) for xq in x_q]

    for j in range(M_GRID):
        xd = Decimal(x_q[j].numerator) / Decimal(x_q[j].denominator)
        rd = Decimal(r_q[j].numerator) / Decimal(r_q[j].denominator)
        rsqd = rd * rd

        exp_half = (-(rsqd / Decimal(2))).exp()
        front = sqrt_2_div_pi * xd * exp_half
        if r_q[j] <= 8:
            p1_val = max(Decimal(0), front - Decimal(1) + sqrt_2_div_pi * decimal_gauss_int(rd))
            p1_iv = (max(0, to_iv_pad(p1_val, PAD_PSI)[0]), to_iv_pad(p1_val, PAD_PSI)[1])
        else:
            # 0 <= psi(x, 1) <= front
            p1_iv = (0, to_iv_pad(front, PAD_PSI)[1])
        psi1_ivs.append(p1_iv)

        d1_val = xd * inv_sqrt_2_pi * exp_half
        d1_ivs.append(to_iv_pad(d1_val, PAD_PSI))

        d50_val = xd * sqrt_50 * inv_sqrt_2_pi * (-(Decimal(25) * rsqd)).exp()
        d50_ivs.append(to_iv_pad(d50_val, PAD_PSI))

        tm = min(Decimal(3), Decimal(5) / Decimal(4) * rsqd)
        gm3_val = (tm - Decimal(1)) * (-(tm / Decimal(2))).exp()
        gm3_ivs.append(to_iv_pad(gm3_val, PAD_PSI))

        xinv_val = xd * inv_sqrt_2_pi
        xinv_ivs.append(to_iv_pad(xinv_val, PAD_PSI))

    # bA, bB exact from ZCols literals (no extra pad needed!)
    ba_ivs = [iv_sub(beta_ivs[j], beta_ivs[j + 1]) for j in range(M_GRID)]
    bb_ivs = [iv_sub(gamma_ivs[j], gamma_ivs[j + 1]) for j in range(M_GRID)]

    bax_ivs = [iv_mul(ba_ivs[j], xinv_ivs[j]) for j in range(M_GRID)]
    bbx_ivs = [iv_mul(bb_ivs[j], xinv_ivs[j]) for j in range(M_GRID)]
    bax_only_ivs = [iv_mul(ba_ivs[j], x_ivs[j]) for j in range(M_GRID)]
    bbx_only_ivs = [iv_mul(bb_ivs[j], x_ivs[j]) for j in range(M_GRID)]

    ja1_iv = iv_dot(ba_ivs, psi1_ivs)
    jb1_iv = iv_dot(bb_ivs, psi1_ivs)
    jd1a_iv = iv_dot(ba_ivs, d1_ivs)
    jd1b_iv = iv_dot(bb_ivs, d1_ivs)
    jd50a_iv = iv_dot(ba_ivs, d50_ivs)
    jd50b_iv = iv_dot(bb_ivs, d50_ivs)
    jr3a_iv = iv_dot(bax_only_ivs, gm3_ivs)
    jr3b_iv = iv_dot(bbx_only_ivs, gm3_ivs)

    a_iv = iv_sub(a0_iv, ja1_iv)
    b_iv = iv_add(b0_iv, jb1_iv)
    ba_diff_iv = iv_sub(b_iv, a_iv)
    delta_iv = iv_of_rat(Fraction(62914839, 100000000))
    c25_iv = iv_of_rat(Fraction(1, 25))
    r1a_iv = iv_sub(iv_sub(ja1_iv, jd1a_iv), iv_mul(c25_iv, jd50a_iv))
    r1b_iv = iv_sub(iv_sub(jb1_iv, jd1b_iv), iv_mul(c25_iv, jd50b_iv))

    print(f"Sanity A     : [{a_iv[0] / Q_DEN:.14f}, {a_iv[1] / Q_DEN:.14f}] (need > 0.62914839)")
    print(f"Sanity B     : [{b_iv[0] / Q_DEN:.14f}, {b_iv[1] / Q_DEN:.14f}]")
    print(f"Sanity B - A : [{ba_diff_iv[0] / Q_DEN:.14f}, {ba_diff_iv[1] / Q_DEN:.14f}] (need < 0.62914839)")
    print(f"Sanity R1 A  : lo = {r1a_iv[0] / Q_DEN:.14f} (need >= 0)")
    print(f"Sanity R1 B  : lo = {r1b_iv[0] / Q_DEN:.14f} (need >= 0)")
    print(f"Sanity R3 A  : hi = {jr3a_iv[1] / Q_DEN:.14f} (need <= 0)")
    print(f"Sanity R3 B  : hi = {jr3b_iv[1] / Q_DEN:.14f} (need <= 0)")
    assert delta_iv[1] < a_iv[0], "A margin FAILED in Python!"
    assert ba_diff_iv[1] < delta_iv[0], "B - A margin FAILED in Python!"
    assert r1a_iv[0] >= 0 and r1b_iv[0] >= 0, "Region I FAILED in Python!"
    assert jr3a_iv[1] <= 0 and jr3b_iv[1] <= 0, "Region III FAILED in Python!"

    # Sanity check every Region II box in Decimal
    min_r2a, min_r2b = Decimal(999), Decimal(999)
    jd1a_hi_dec = Decimal(jd1a_iv[1]) / Q_DEC
    jd1b_hi_dec = Decimal(jd1b_iv[1]) / Q_DEC
    for idx, (lo_q, hi_q) in enumerate(boxes):
        sq_lo = (Decimal(lo_q.numerator) / Decimal(lo_q.denominator)).sqrt()
        hi_d = Decimal(hi_q.numerator) / Decimal(hi_q.denominator)
        sa = Decimal(0)
        sb = Decimal(0)
        for j in range(M_GRID):
            arg = hi_d * (Decimal(r_sq_q[j].numerator) / Decimal(r_sq_q[j].denominator)) / Decimal(2)
            if arg < Decimal(80):
                ev = (-arg).exp()
                sa += (Decimal(bax_ivs[j][0]) / Q_DEC) * ev
                sb += (Decimal(bbx_ivs[j][0]) / Q_DEC) * ev
        ma = sq_lo * sa - jd1a_hi_dec
        mb = sq_lo * sb - jd1b_hi_dec
        if ma < min_r2a:
            min_r2a = ma
        if mb < min_r2b:
            min_r2b = mb
        if ma <= 0 or mb <= 0:
            raise AssertionError(f"Region II box {idx} [{lo_q}, {hi_q}] FAILED: ma={ma}, mb={mb}")
    print(f"Sanity R2 A min margin: {float(min_r2a):.12f} (> 0 OK)")
    print(f"Sanity R2 B min margin: {float(min_r2b):.12f} (> 0 OK)")

    # 1. PsiCache_00 .. PsiCache_03 (60 coords each)
    for b in range(4):
        lines = [
            "import Main.Grid.CertificateGrid",
            "import Main.Numeric.Interval",
            "import Main.Numeric.Cert.PsiIntervals",
            "import Main.Numeric.Cert.ZColTheory",
            "",
            f"namespace KomlosConjecture.Numeric.Cert.PsiCache_{b:02d}",
            "",
            "open KomlosConjecture.Grid.CertificateGrid",
            "open KomlosConjecture.Numeric.Interval",
            "open KomlosConjecture.Numeric.Cert.PsiIntervals",
            "open KomlosConjecture.Numeric.Cert.ZColTheory",
            "",
        ]
        for j in range(60 * b, 60 * (b + 1)):
            lines += [
                f"def p1C_{j:03d} : Interval := {fmt_iv(psi1_ivs[j])}",
                f"def d1C_{j:03d} : Interval := {fmt_iv(d1_ivs[j])}",
                f"def d50C_{j:03d} : Interval := {fmt_iv(d50_ivs[j])}",
                f"def gm3C_{j:03d} : Interval := {fmt_iv(gm3_ivs[j])}",
                f"def xinvC_{j:03d} : Interval := {fmt_iv(xinv_ivs[j])}",
                f"theorem p1C_ok_{j:03d} : checkIntervalSub p1C_{j:03d} (psiAtOneInt ⟨{j}, by decide⟩) = true := by decide +kernel",
                f"theorem d1C_ok_{j:03d} : checkIntervalSub d1C_{j:03d} (psiDerivAtOneInt ⟨{j}, by decide⟩) = true := by decide +kernel",
                f"theorem d50C_ok_{j:03d} : checkIntervalSub d50C_{j:03d} (psiDerivAt1_50Int ⟨{j}, by decide⟩) = true := by decide +kernel",
                f"theorem gm3C_ok_{j:03d} : checkIntervalSub gm3C_{j:03d} (gMin3Int ⟨{j}, by decide⟩) = true := by decide +kernel",
                f"theorem xinvC_ok_{j:03d} : checkIntervalSub xinvC_{j:03d} (xInvSqrtTwoPiList.getD {j} (ofInt 0)) = true := by decide +kernel",
                "",
            ]
        lines += [f"end KomlosConjecture.Numeric.Cert.PsiCache_{b:02d}", ""]
        p = os.path.join(cert_dir, f"PsiCache_{b:02d}.lean")
        with open(p, "w", encoding="utf-8") as f:
            f.write("\n".join(lines))
        print(f"Wrote {p}")

    # 2. PsiCache.lean aggregator
    def mk_fin240_sound(thm_name: str, list_name: str, target_expr: str, raw_thm: str, ok_prefix: str) -> list[str]:
        return [
            f"theorem {thm_name} (j : Fin M_grid) :",
            f"    Contains ({list_name}.getD j.val (ofInt 0)) ({target_expr}) := by",
            "  have h240 : j.val < 240 := j.isLt",
            "  let k : Fin 240 := ⟨j.val, h240⟩",
            "  have hjk : j = k := Fin.ext rfl",
            "  change Contains _ _",
            "  rw [hjk]",
            "  fin_cases k",
        ] + [
            f"  · exact checkIntervalSub_sound ({raw_thm} ⟨{j}, by decide⟩) {ok_prefix}_{j:03d}"
            for j in range(M_GRID)
        ]

    psi_agg = [
        "import Main.Numeric.Cert.PsiCache_00",
        "import Main.Numeric.Cert.PsiCache_01",
        "import Main.Numeric.Cert.PsiCache_02",
        "import Main.Numeric.Cert.PsiCache_03",
        "import Main.Grid.CertificateGrid",
        "import Main.Init.PsiFunction",
        "import Main.Numeric.Interval",
        "import Main.Numeric.ScalarComparison",
        "import Main.Numeric.Cert.PsiIntervals",
        "import Main.Numeric.Cert.ZColTheory",
        "import Main.Numeric.Cert.Stage9dTheory",
        "import Mathlib.Tactic.FinCases",
        "",
        "namespace KomlosConjecture.Numeric.Cert.PsiCache",
        "",
        "open KomlosConjecture.Grid.CertificateGrid",
        "open KomlosConjecture.Init.PsiFunction",
        "open KomlosConjecture.Numeric.Interval",
        "open KomlosConjecture.Numeric.ScalarComparison",
        "open KomlosConjecture.Numeric.Cert.PsiIntervals",
        "open KomlosConjecture.Numeric.Cert.ZColTheory",
        "open KomlosConjecture.Numeric.Cert.Stage9dTheory",
        "open KomlosConjecture.Numeric.Cert.PsiCache_00",
        "open KomlosConjecture.Numeric.Cert.PsiCache_01",
        "open KomlosConjecture.Numeric.Cert.PsiCache_02",
        "open KomlosConjecture.Numeric.Cert.PsiCache_03",
        "",
        f"def psiAtOneCList : List Interval := [{', '.join(f'p1C_{j:03d}' for j in range(M_GRID))}]",
        f"def psiDerivAtOneCList : List Interval := [{', '.join(f'd1C_{j:03d}' for j in range(M_GRID))}]",
        f"def psiDerivAt1_50CList : List Interval := [{', '.join(f'd50C_{j:03d}' for j in range(M_GRID))}]",
        f"def gMin3CList : List Interval := [{', '.join(f'gm3C_{j:03d}' for j in range(M_GRID))}]",
        f"def xInvSqrtTwoPiCList : List Interval := [{', '.join(f'xinvC_{j:03d}' for j in range(M_GRID))}]",
        "",
        "theorem psiAtOneCList_length : psiAtOneCList.length = M_grid := by decide +kernel",
        "theorem psiDerivAtOneCList_length : psiDerivAtOneCList.length = M_grid := by decide +kernel",
        "theorem psiDerivAt1_50CList_length : psiDerivAt1_50CList.length = M_grid := by decide +kernel",
        "theorem gMin3CList_length : gMin3CList.length = M_grid := by decide +kernel",
        "theorem xInvSqrtTwoPiCList_length : xInvSqrtTwoPiCList.length = M_grid := by decide +kernel",
        "",
    ]
    psi_agg += mk_fin240_sound("psiAtOneCList_sound", "psiAtOneCList", "psi (xGrid k.succ) 1", "psiAtOneInt_sound", "p1C_ok")
    psi_agg.append("")
    # Fix j vs k in mk_fin240_sound: use exact clean Fin 240 helper instead!
    psi_agg = psi_agg[:psi_agg.index("theorem psiAtOneCList_sound (j : Fin M_grid) :")]

    def mk_fin240_clean(thm_name: str, list_name: str, pred_expr: str, raw_thm: str, ok_prefix: str) -> list[str]:
        return [
            f"theorem {thm_name} (j : Fin M_grid) :",
            f"    Contains ({list_name}.getD j.val (ofInt 0)) ({pred_expr}) := by",
            "  fin_cases j",
        ] + [
            f"  · exact checkIntervalSub_sound ({raw_thm} ⟨{j}, by decide⟩) {ok_prefix}_{j:03d}"
            for j in range(M_GRID)
        ] + [""]

    psi_agg += mk_fin240_clean("psiAtOneCList_sound", "psiAtOneCList", "psi (xGrid j.succ) 1", "psiAtOneInt_sound", "p1C_ok")
    psi_agg += mk_fin240_clean("psiDerivAtOneCList_sound", "psiDerivAtOneCList", "psiDeriv (xGrid j.succ) 1", "psiDerivAtOneInt_sound", "d1C_ok")
    psi_agg += mk_fin240_clean("psiDerivAt1_50CList_sound", "psiDerivAt1_50CList", "psiDeriv (xGrid j.succ) (1 / 50)", "psiDerivAt1_50Int_sound", "d50C_ok")
    psi_agg += mk_fin240_clean("gMin3CList_sound", "gMin3CList", "gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2))", "gMin3Int_sound", "gm3C_ok")
    psi_agg += mk_fin240_clean("xInvSqrtTwoPiCList_sound", "xInvSqrtTwoPiCList", "xGrid j.succ / Real.sqrt (2 * Real.pi)", "xInvSqrtTwoPiList_sound_eq", "xinvC_ok")
    psi_agg += ["end KomlosConjecture.Numeric.Cert.PsiCache", ""]
    with open(os.path.join(cert_dir, "PsiCache.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(psi_agg))
    print("Wrote Main/Numeric/Cert/PsiCache.lean")

    # 3. CoeffsAndMargins.lean
    cm_lines = [
        "import Main.Grid.CertificateGrid",
        "import Main.Numeric.Interval",
        "import Main.Numeric.ScalarComparison",
        "import Main.Init.PotentialsInit",
        "import Main.Numeric.Cert.GridIntervals",
        "import Main.Numeric.Cert.BoxCoverTheory",
        "import Main.Numeric.Cert.ProfileConstruct",
        "import Main.Numeric.Cert.PsiIntervals",
        "import Main.Numeric.Cert.ZColTheory",
        "import Main.Numeric.Cert.SpeedAndE",
        "import Main.Numeric.Cert.ZCols",
        "import Main.Numeric.Cert.Stage9dTheory",
        "import Main.Numeric.Cert.PsiCache",
        "",
        "namespace KomlosConjecture.Numeric.Cert.CoeffsAndMargins",
        "",
        "open KomlosConjecture.Grid.CertificateGrid",
        "open KomlosConjecture.Numeric.Interval",
        "open KomlosConjecture.Numeric.ScalarComparison",
        "open KomlosConjecture.Init.PotentialsInit",
        "open KomlosConjecture.Numeric.Cert.GridIntervals",
        "open KomlosConjecture.Numeric.Cert.BoxCoverTheory",
        "open KomlosConjecture.Numeric.Cert.ProfileConstruct",
        "open KomlosConjecture.Numeric.Cert.PsiIntervals",
        "open KomlosConjecture.Numeric.Cert.ZColTheory",
        "open KomlosConjecture.Numeric.Cert.SpeedAndE",
        "open KomlosConjecture.Numeric.Cert.ZCols",
        "open KomlosConjecture.Numeric.Cert.Stage9dTheory",
        "open KomlosConjecture.Numeric.Cert.PsiCache",
        "",
        f"def bAList : List Interval := {fmt_list(ba_ivs)}",
        f"def bBList : List Interval := {fmt_list(bb_ivs)}",
        f"def bAXList : List Interval := {fmt_list(bax_ivs)}",
        f"def bBXList : List Interval := {fmt_list(bbx_ivs)}",
        f"def bAXOnlyList : List Interval := {fmt_list(bax_only_ivs)}",
        f"def bBXOnlyList : List Interval := {fmt_list(bbx_only_ivs)}",
        "",
        f"def JA1Int : Interval := {fmt_iv(ja1_iv)}",
        f"def JB1Int : Interval := {fmt_iv(jb1_iv)}",
        f"def JD1AInt : Interval := {fmt_iv(jd1a_iv)}",
        f"def JD1BInt : Interval := {fmt_iv(jd1b_iv)}",
        f"def JD50AInt : Interval := {fmt_iv(jd50a_iv)}",
        f"def JD50BInt : Interval := {fmt_iv(jd50b_iv)}",
        f"def JR3AInt : Interval := {fmt_iv(jr3a_iv)}",
        f"def JR3BInt : Interval := {fmt_iv(jr3b_iv)}",
        "",
        "theorem bAList_sub : checkIntervalListSub bAList (adjDiffList betaList) = true := by decide +kernel",
        "theorem bBList_sub : checkIntervalListSub bBList (adjDiffList gammaList) = true := by decide +kernel",
        "theorem bAXList_sub : checkIntervalListSub bAXList (zipMulList bAList xInvSqrtTwoPiCList) = true := by decide +kernel",
        "theorem bBXList_sub : checkIntervalListSub bBXList (zipMulList bBList xInvSqrtTwoPiCList) = true := by decide +kernel",
        "theorem bAXOnlyList_sub : checkIntervalListSub bAXOnlyList (zipMulList bAList xIntList) = true := by decide +kernel",
        "theorem bBXOnlyList_sub : checkIntervalListSub bBXOnlyList (zipMulList bBList xIntList) = true := by decide +kernel",
        "",
        "theorem bAList_length : bAList.length = M_grid := by decide +kernel",
        "theorem bBList_length : bBList.length = M_grid := by decide +kernel",
        "theorem bAXList_length : bAXList.length = M_grid := by decide +kernel",
        "theorem bBXList_length : bBXList.length = M_grid := by decide +kernel",
        "theorem bAXOnlyList_length : bAXOnlyList.length = M_grid := by decide +kernel",
        "theorem bBXOnlyList_length : bBXOnlyList.length = M_grid := by decide +kernel",
        "",
        "theorem JA1Int_sub : checkIntervalSub JA1Int (dotList bAList psiAtOneCList) = true := by decide +kernel",
        "theorem JB1Int_sub : checkIntervalSub JB1Int (dotList bBList psiAtOneCList) = true := by decide +kernel",
        "theorem JD1AInt_sub : checkIntervalSub JD1AInt (dotList bAList psiDerivAtOneCList) = true := by decide +kernel",
        "theorem JD1BInt_sub : checkIntervalSub JD1BInt (dotList bBList psiDerivAtOneCList) = true := by decide +kernel",
        "theorem JD50AInt_sub : checkIntervalSub JD50AInt (dotList bAList psiDerivAt1_50CList) = true := by decide +kernel",
        "theorem JD50BInt_sub : checkIntervalSub JD50BInt (dotList bBList psiDerivAt1_50CList) = true := by decide +kernel",
        "theorem JR3AInt_sub : checkIntervalSub JR3AInt (dotList bAXOnlyList gMin3CList) = true := by decide +kernel",
        "theorem JR3BInt_sub : checkIntervalSub JR3BInt (dotList bBXOnlyList gMin3CList) = true := by decide +kernel",
        "",
        "theorem h160_bA_sound (j : Fin M_grid) : Contains (bAList.getD j.val (ofInt 0)) (bAVal h160ProfileData j) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bAList_sub",
        "  exact checkIntervalSub_sound (adjDiff_fin_sound betaList_length h160_beta_sound j) (hget j.val (by rw [bAList_length]; exact j.isLt))",
        "",
        "theorem h160_bB_sound (j : Fin M_grid) : Contains (bBList.getD j.val (ofInt 0)) (bBVal h160ProfileData j) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bBList_sub",
        "  exact checkIntervalSub_sound (adjDiff_fin_sound gammaList_length h160_gamma_sound j) (hget j.val (by rw [bBList_length]; exact j.isLt))",
        "",
        "theorem h160_bAX_sound (j : Fin M_grid) : Contains (bAXList.getD j.val (ofInt 0)) (bAVal h160ProfileData j * (xGrid j.succ / Real.sqrt (2 * Real.pi))) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bAXList_sub",
        "  have hlen : bAList.length = xInvSqrtTwoPiCList.length := bAList_length.trans xInvSqrtTwoPiCList_length.symm",
        "  have hraw := zipMulList_sound hlen (fun k hk => h160_bA_sound ⟨k, by rw [← bAList_length]; exact hk⟩) (fun k hk => xInvSqrtTwoPiCList_sound ⟨k, by rw [← xInvSqrtTwoPiCList_length]; exact hk⟩) j.val (by rw [bAList_length]; exact j.isLt)",
        "  exact checkIntervalSub_sound hraw (hget j.val (by rw [bAXList_length]; exact j.isLt))",
        "",
        "theorem h160_bBX_sound (j : Fin M_grid) : Contains (bBXList.getD j.val (ofInt 0)) (bBVal h160ProfileData j * (xGrid j.succ / Real.sqrt (2 * Real.pi))) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bBXList_sub",
        "  have hlen : bBList.length = xInvSqrtTwoPiCList.length := bBList_length.trans xInvSqrtTwoPiCList_length.symm",
        "  have hraw := zipMulList_sound hlen (fun k hk => h160_bB_sound ⟨k, by rw [← bBList_length]; exact hk⟩) (fun k hk => xInvSqrtTwoPiCList_sound ⟨k, by rw [← xInvSqrtTwoPiCList_length]; exact hk⟩) j.val (by rw [bBList_length]; exact j.isLt)",
        "  exact checkIntervalSub_sound hraw (hget j.val (by rw [bBXList_length]; exact j.isLt))",
        "",
        "theorem h160_bAXOnly_sound (j : Fin M_grid) : Contains (bAXOnlyList.getD j.val (ofInt 0)) (bAVal h160ProfileData j * xGrid j.succ) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bAXOnlyList_sub",
        "  have hlen : bAList.length = xIntList.length := bAList_length.trans xIntList_length.symm",
        "  have hraw := zipMulList_sound hlen (fun k hk => h160_bA_sound ⟨k, by rw [← bAList_length]; exact hk⟩) (fun k hk => xIntList_sound ⟨k, by rw [← xIntList_length]; exact hk⟩) j.val (by rw [bAList_length]; exact j.isLt)",
        "  exact checkIntervalSub_sound hraw (hget j.val (by rw [bAXOnlyList_length]; exact j.isLt))",
        "",
        "theorem h160_bBXOnly_sound (j : Fin M_grid) : Contains (bBXOnlyList.getD j.val (ofInt 0)) (bBVal h160ProfileData j * xGrid j.succ) := by",
        "  obtain ⟨_, hget⟩ := checkIntervalListSub_sound bBXOnlyList_sub",
        "  have hlen : bBList.length = xIntList.length := bBList_length.trans xIntList_length.symm",
        "  have hraw := zipMulList_sound hlen (fun k hk => h160_bB_sound ⟨k, by rw [← bBList_length]; exact hk⟩) (fun k hk => xIntList_sound ⟨k, by rw [← xIntList_length]; exact hk⟩) j.val (by rw [bBList_length]; exact j.isLt)",
        "  exact checkIntervalSub_sound hraw (hget j.val (by rw [bBXOnlyList_length]; exact j.isLt))",
        "",
        "theorem h160_JA1_sound : Contains JA1Int (JFun (bAVal h160ProfileData) 1) :=",
        "  checkIntervalSub_sound (dotList_sound bAList_length psiAtOneCList_length h160_bA_sound psiAtOneCList_sound) JA1Int_sub",
        "theorem h160_JB1_sound : Contains JB1Int (JFun (bBVal h160ProfileData) 1) :=",
        "  checkIntervalSub_sound (dotList_sound bBList_length psiAtOneCList_length h160_bB_sound psiAtOneCList_sound) JB1Int_sub",
        "theorem h160_JD1A_sound : Contains JD1AInt (JDeriv (bAVal h160ProfileData) 1) :=",
        "  checkIntervalSub_sound (dotList_sound bAList_length psiDerivAtOneCList_length h160_bA_sound psiDerivAtOneCList_sound) JD1AInt_sub",
        "theorem h160_JD1B_sound : Contains JD1BInt (JDeriv (bBVal h160ProfileData) 1) :=",
        "  checkIntervalSub_sound (dotList_sound bBList_length psiDerivAtOneCList_length h160_bB_sound psiDerivAtOneCList_sound) JD1BInt_sub",
        "theorem h160_JD50A_sound : Contains JD50AInt (JDeriv (bAVal h160ProfileData) (1 / 50)) :=",
        "  checkIntervalSub_sound (dotList_sound bAList_length psiDerivAt1_50CList_length h160_bA_sound psiDerivAt1_50CList_sound) JD50AInt_sub",
        "theorem h160_JD50B_sound : Contains JD50BInt (JDeriv (bBVal h160ProfileData) (1 / 50)) :=",
        "  checkIntervalSub_sound (dotList_sound bBList_length psiDerivAt1_50CList_length h160_bB_sound psiDerivAt1_50CList_sound) JD50BInt_sub",
        "theorem h160_JR3A_sound : Contains JR3AInt (JDeriv2Region3Sum (bAVal h160ProfileData)) :=",
        "  checkIntervalSub_sound (dotList_sound bAXOnlyList_length gMin3CList_length h160_bAXOnly_sound gMin3CList_sound) JR3AInt_sub",
        "theorem h160_JR3B_sound : Contains JR3BInt (JDeriv2Region3Sum (bBVal h160ProfileData)) :=",
        "  checkIntervalSub_sound (dotList_sound bBXOnlyList_length gMin3CList_length h160_bBXOnly_sound gMin3CList_sound) JR3BInt_sub",
        "",
        "theorem h160_R1_A : 0 ≤ JFun (bAVal h160ProfileData) 1 - JDeriv (bAVal h160ProfileData) 1 - (1 / 25 : ℝ) * JDeriv (bAVal h160ProfileData) (1 / 50) :=",
        "  r1_check_sound h160_JA1_sound h160_JD1A_sound h160_JD50A_sound (by decide +kernel)",
        "theorem h160_R1_B : 0 ≤ JFun (bBVal h160ProfileData) 1 - JDeriv (bBVal h160ProfileData) 1 - (1 / 25 : ℝ) * JDeriv (bBVal h160ProfileData) (1 / 50) :=",
        "  r1_check_sound h160_JB1_sound h160_JD1B_sound h160_JD50B_sound (by decide +kernel)",
        "theorem h160_R3_A : JDeriv2Region3Sum (bAVal h160ProfileData) ≤ 0 :=",
        "  r3_check_sound h160_JR3A_sound (by decide +kernel)",
        "theorem h160_R3_B : JDeriv2Region3Sum (bBVal h160ProfileData) ≤ 0 :=",
        "  r3_check_sound h160_JR3B_sound (by decide +kernel)",
        "theorem h160_A_margin : deltaCert < AVal h160ProfileData :=",
        "  A_margin_check_sound h160_A0_sound h160_JA1_sound (by decide +kernel)",
        "theorem h160_BA_margin : BVal h160ProfileData - AVal h160ProfileData < deltaCert :=",
        "  BA_margin_check_sound h160_A0_sound h160_B0_sound h160_JA1_sound h160_JB1_sound (by decide +kernel)",
        "",
        "end KomlosConjecture.Numeric.Cert.CoeffsAndMargins",
        "",
    ]
    with open(os.path.join(cert_dir, "CoeffsAndMargins.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(cm_lines))
    print("Wrote Main/Numeric/Cert/CoeffsAndMargins.lean")

    # 4. R2A_00.. and R2B_00.. (10 boxes per file, 1 decide +kernel per box)
    n_chunks = (len(boxes) + BOX_CHUNK - 1) // BOX_CHUNK
    for tag, bx_name, jd_name in [("A", "bAXList", "JD1AInt"), ("B", "bBXList", "JD1BInt")]:
        for c in range(n_chunks):
            lo_i = c * BOX_CHUNK
            hi_i = min(len(boxes), lo_i + BOX_CHUNK)
            lines = [
                "import Main.Numeric.Cert.PsiIntervals",
                "import Main.Numeric.Cert.CoeffsAndMargins",
                "",
                f"namespace KomlosConjecture.Numeric.Cert.R2{tag}_{c:02d}",
                "",
                "open KomlosConjecture.Numeric.Cert.PsiIntervals",
                "open KomlosConjecture.Numeric.Cert.CoeffsAndMargins",
                "",
            ]
            for idx in range(lo_i, hi_i):
                lo_q, hi_q = boxes[idx]
                lines += [
                    f"def r2{tag.lower()}_p_{idx:03d} : ℚ × ℚ := ({fmt_rat(lo_q)}, {fmt_rat(hi_q)})",
                    f"theorem r2{tag.lower()}_ok_{idx:03d} : checkRegion2Box {bx_name} {jd_name}.hi r2{tag.lower()}_p_{idx:03d}.1 r2{tag.lower()}_p_{idx:03d}.2 = true := by decide +kernel",
                    "",
                ]
            lines += [f"end KomlosConjecture.Numeric.Cert.R2{tag}_{c:02d}", ""]
            p = os.path.join(cert_dir, f"R2{tag}_{c:02d}.lean")
            with open(p, "w", encoding="utf-8") as f:
                f.write("\n".join(lines))
        print(f"Wrote R2{tag}_00.lean .. R2{tag}_{n_chunks - 1:02d}.lean")

    # 5. R2All.lean aggregator
    r2_imports = (
        [f"import Main.Numeric.Cert.R2A_{c:02d}" for c in range(n_chunks)]
        + [f"import Main.Numeric.Cert.R2B_{c:02d}" for c in range(n_chunks)]
    )
    r2_opens = (
        [f"open KomlosConjecture.Numeric.Cert.R2A_{c:02d}" for c in range(n_chunks)]
        + [f"open KomlosConjecture.Numeric.Cert.R2B_{c:02d}" for c in range(n_chunks)]
    )
    pa_list = ", ".join(f"r2a_p_{i:03d}" for i in range(len(boxes)))
    pb_list = ", ".join(f"r2b_p_{i:03d}" for i in range(len(boxes)))
    r2_lines = (
        r2_imports
        + [
            "import Main.Numeric.CertificateData",
            "import Main.Numeric.ScalarComparison",
            "import Main.Init.PotentialsInit",
            "import Main.Numeric.Cert.ProfileConstruct",
            "import Main.Numeric.Cert.PsiIntervals",
            "import Main.Numeric.Cert.Region2CoverCheck",
            "import Main.Numeric.Cert.CoeffsAndMargins",
            "",
            "namespace KomlosConjecture.Numeric.Cert.R2All",
            "",
            "open KomlosConjecture.Numeric.CertificateData",
            "open KomlosConjecture.Numeric.ScalarComparison",
            "open KomlosConjecture.Init.PotentialsInit",
            "open KomlosConjecture.Numeric.Cert.ProfileConstruct",
            "open KomlosConjecture.Numeric.Cert.PsiIntervals",
            "open KomlosConjecture.Numeric.Cert.Region2CoverCheck",
            "open KomlosConjecture.Numeric.Cert.CoeffsAndMargins",
        ]
        + r2_opens
        + [
            "",
            f"private theorem region2BoxesQ_eq_A : region2BoxesQ = [{pa_list}] := by decide +kernel",
            f"private theorem region2BoxesQ_eq_B : region2BoxesQ = [{pb_list}] := by decide +kernel",
            "",
            "theorem h160_R2_A :",
            "    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50, ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ z ∧ z ≤ hi ∧",
            "      JDeriv (bAVal h160ProfileData) 1 ≤ JDerivBoxLower (bAVal h160ProfileData) lo hi := by",
            "  intro z hz",
            "  obtain ⟨p, hp, _, hlo, hhi⟩ := region2BoxesQ_cover z hz",
            "  have hok : checkRegion2Box bAXList JD1AInt.hi p.1 p.2 = true := by",
            "    rw [region2BoxesQ_eq_A] at hp",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
        ]
        + [
            f"    {'rcases hp with rfl | hp' if i + 1 < len(boxes) else 'subst hp'}"
            "\n"
            f"    {'· exact r2a_ok_' + f'{i:03d}' if i + 1 < len(boxes) else 'exact r2a_ok_' + f'{i:03d}'}"
            for i in range(len(boxes))
        ]
        + [
            "  have hres := checkRegion2Box_sound h160_JD1A_sound le_rfl (bAVal_nonneg h160ProfileData) bAXList_length h160_bAX_sound hok",
            "  exact ⟨(p.1 : ℝ), (p.2 : ℝ), hres.1, hlo, hhi, hres.2⟩",
            "",
            "theorem h160_R2_B :",
            "    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50, ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ z ∧ z ≤ hi ∧",
            "      JDeriv (bBVal h160ProfileData) 1 ≤ JDerivBoxLower (bBVal h160ProfileData) lo hi := by",
            "  intro z hz",
            "  obtain ⟨p, hp, _, hlo, hhi⟩ := region2BoxesQ_cover z hz",
            "  have hok : checkRegion2Box bBXList JD1BInt.hi p.1 p.2 = true := by",
            "    rw [region2BoxesQ_eq_B] at hp",
            "    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp",
        ]
        + [
            f"    {'rcases hp with rfl | hp' if i + 1 < len(boxes) else 'subst hp'}"
            "\n"
            f"    {'· exact r2b_ok_' + f'{i:03d}' if i + 1 < len(boxes) else 'exact r2b_ok_' + f'{i:03d}'}"
            for i in range(len(boxes))
        ]
        + [
            "  have hres := checkRegion2Box_sound h160_JD1B_sound le_rfl (bBVal_nonneg h160ProfileData) bBXList_length h160_bBX_sound hok",
            "  exact ⟨(p.1 : ℝ), (p.2 : ℝ), hres.1, hlo, hhi, hres.2⟩",
            "",
            "end KomlosConjecture.Numeric.Cert.R2All",
            "",
        ]
    )
    with open(os.path.join(cert_dir, "R2All.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(r2_lines))
    print("Wrote Main/Numeric/Cert/R2All.lean")

    print(f"\nSequential build command (n_chunks={n_chunks}):")
    print(f"systemd-run --user --scope -p MemoryMax=12G -p MemorySwapMax=0 bash -c '")
    print("  for f in PsiCache_00 PsiCache_01 PsiCache_02 PsiCache_03 PsiCache CoeffsAndMargins; do lake build Main.Numeric.Cert.$f || exit 1; done")
    seq = " ".join(f"{c:02d}" for c in range(n_chunks))
    print(f"  for c in {seq}; do lake build Main.Numeric.Cert.R2A_$c || exit 1; done")
    print(f"  for c in {seq}; do lake build Main.Numeric.Cert.R2B_$c || exit 1; done")
    print("  lake build Main.Numeric.Cert.R2All")
    print("'")


if __name__ == "__main__":
    main()

import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.ScalarComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Numeric.Cert.R2FastTheory

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.ScalarComparison

/-- Fixed-point scale `10 ^ 12` for fast pure-`Nat` Region II lower bounds. -/
def S_fast : ℕ := 10 ^ 12

lemma S_fast_pos_nat : 0 < S_fast := by
  unfold S_fast
  positivity

lemma S_fast_pos : (0 : ℝ) < (S_fast : ℝ) := by
  norm_num [S_fast]

lemma S_fast_ne_zero : (S_fast : ℝ) ≠ 0 :=
  S_fast_pos.ne'

/-- Downscale a nonnegative interval lower bound from `10 ^ 32` to `10 ^ 12`. -/
def toFastNat (I : Interval) : ℕ :=
  I.lo.toNat / (10 ^ 20)

/-- Upscale a nonnegative interval upper bound from `10 ^ 32` to `10 ^ 12`. -/
def toFastTargetNat (I : Interval) : ℕ :=
  (I.hi.toNat + 10 ^ 20 - 1) / (10 ^ 20)

lemma toFastNat_sound {I : Interval} {x : ℝ} (hx0 : 0 ≤ x) (hx : Contains I x) :
    ((toFastNat I : ℕ) : ℝ) / (S_fast : ℝ) ≤ x := by
  by_cases hlo : I.lo ≤ 0
  · have hzero : toFastNat I = 0 := by
      unfold toFastNat
      rw [Int.toNat_of_nonpos hlo, Nat.zero_div]
    rw [hzero, Nat.cast_zero, zero_div]
    exact hx0
  · have hlo_pos : 0 ≤ I.lo := le_of_not_ge hlo
    have hnat_eq : ((I.lo.toNat : ℕ) : ℝ) = (I.lo : ℝ) := by
      have h1 := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg hlo_pos)
      simpa only [Int.cast_natCast] using h1
    have hdiv_le : ((toFastNat I : ℕ) : ℝ) * ((10 ^ 20 : ℕ) : ℝ) ≤ (I.lo.toNat : ℝ) := by
      have h : toFastNat I * 10 ^ 20 ≤ I.lo.toNat := Nat.div_mul_le_self I.lo.toNat (10 ^ 20)
      exact_mod_cast h
    have hq_eq : ((10 ^ 20 : ℕ) : ℝ) * (S_fast : ℝ) = (Q_den : ℝ) := by
      norm_num [S_fast, Q_den]
    calc ((toFastNat I : ℕ) : ℝ) / (S_fast : ℝ)
        = (((toFastNat I : ℕ) : ℝ) * ((10 ^ 20 : ℕ) : ℝ)) / (Q_den : ℝ) := by
            rw [← hq_eq]
            field_simp [S_fast_ne_zero]
      _ ≤ (I.lo : ℝ) / (Q_den : ℝ) := by
            rw [← hnat_eq]
            exact div_le_div_of_nonneg_right hdiv_le Q_den_pos.le
      _ ≤ x := hx.1

lemma toFastTargetNat_sound {I : Interval} {x : ℝ} (hx0 : 0 ≤ x) (hx : Contains I x) :
    x ≤ ((toFastTargetNat I : ℕ) : ℝ) / (S_fast : ℝ) := by
  have hhi_div : 0 ≤ (I.hi : ℝ) / (Q_den : ℝ) := hx0.trans hx.2
  have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by
    have hmul : 0 ≤ ((I.hi : ℝ) / (Q_den : ℝ)) * (Q_den : ℝ) :=
      mul_nonneg hhi_div Q_den_pos.le
    rwa [div_mul_cancel₀ _ Q_den_ne_zero] at hmul
  have hhi : 0 ≤ I.hi := by
    rw [← Int.cast_zero] at hhiR
    exact Int.cast_le.mp hhiR
  have hnat_eq : ((I.hi.toNat : ℕ) : ℝ) = (I.hi : ℝ) := by
    have h1 := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg hhi)
    simpa only [Int.cast_natCast] using h1
  have hle_ceil : I.hi.toNat ≤ toFastTargetNat I * 10 ^ 20 := by
    unfold toFastTargetNat
    have hd := Nat.div_add_mod (I.hi.toNat + 10 ^ 20 - 1) (10 ^ 20)
    have hm := Nat.mod_lt (I.hi.toNat + 10 ^ 20 - 1) (by positivity : 0 < 10 ^ 20)
    rw [mul_comm]
    omega
  have hceilR : (I.hi.toNat : ℝ) ≤ ((toFastTargetNat I : ℕ) : ℝ) * ((10 ^ 20 : ℕ) : ℝ) := by
    exact_mod_cast hle_ceil
  have hq_eq : ((10 ^ 20 : ℕ) : ℝ) * (S_fast : ℝ) = (Q_den : ℝ) := by
    norm_num [S_fast, Q_den]
  calc x ≤ (I.hi : ℝ) / (Q_den : ℝ) := hx.2
    _ = (I.hi.toNat : ℝ) / (Q_den : ℝ) := by rw [hnat_eq]
    _ ≤ (((toFastTargetNat I : ℕ) : ℝ) * ((10 ^ 20 : ℕ) : ℝ)) / (Q_den : ℝ) :=
          div_le_div_of_nonneg_right hceilR Q_den_pos.le
    _ = ((toFastTargetNat I : ℕ) : ℝ) / (S_fast : ℝ) := by
          rw [← hq_eq]
          field_simp [S_fast_ne_zero]

def sqStepNat (x : ℕ) : ℕ := (x * x) / S_fast

def pow2PowNat (x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => pow2PowNat (sqStepNat x) k

lemma pow2PowNat_sound (k : ℕ) : ∀ {x : ℕ} {y : ℝ},
    (x : ℝ) / (S_fast : ℝ) ≤ y →
    ((pow2PowNat x k : ℕ) : ℝ) / (S_fast : ℝ) ≤ y ^ (2 ^ k) := by
  induction k with
  | zero =>
    intro x y hxy
    simpa [pow2PowNat] using hxy
  | succ k ih =>
    intro x y hxy
    dsimp [pow2PowNat]
    have hx_nn : 0 ≤ (x : ℝ) / (S_fast : ℝ) := div_nonneg (Nat.cast_nonneg x) S_fast_pos.le
    have hsq_nat : ((sqStepNat x : ℕ) : ℝ) * (S_fast : ℝ) ≤ (x : ℝ) * (x : ℝ) := by
      have h : sqStepNat x * S_fast ≤ x * x := Nat.div_mul_le_self (x * x) S_fast
      exact_mod_cast h
    have hsq : ((sqStepNat x : ℕ) : ℝ) / (S_fast : ℝ) ≤ y ^ 2 := by
      calc ((sqStepNat x : ℕ) : ℝ) / (S_fast : ℝ)
          = (((sqStepNat x : ℕ) : ℝ) * (S_fast : ℝ)) / ((S_fast : ℝ) * (S_fast : ℝ)) := by
              field_simp [S_fast_ne_zero]
        _ ≤ ((x : ℝ) * (x : ℝ)) / ((S_fast : ℝ) * (S_fast : ℝ)) :=
              div_le_div_of_nonneg_right hsq_nat (mul_pos S_fast_pos S_fast_pos).le
        _ = ((x : ℝ) / (S_fast : ℝ)) ^ 2 := by ring
        _ ≤ y ^ 2 := pow_le_pow_left₀ hx_nn hxy 2
    have hstep := ih hsq
    refine hstep.trans_eq ?_
    rw [← pow_mul, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]

/-- Certified `Nat` lower bound on `S_fast * exp (-z)` for `0 ≤ z ≤ zNat / S_fast`. -/
def expLowerNat (zNat : ℕ) : ℕ :=
  if 20 * S_fast ≤ zNat then 0
  else pow2PowNat (S_fast - (zNat + 65535) / 65536) 16

lemma expLowerNat_sound {zNat : ℕ} {z : ℝ} (hz : z ≤ (zNat : ℝ) / (S_fast : ℝ)) :
    ((expLowerNat zNat : ℕ) : ℝ) / (S_fast : ℝ) ≤ Real.exp (-z) := by
  unfold expLowerNat
  by_cases hbig : 20 * S_fast ≤ zNat
  · rw [ite_eq_left hbig, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le
  · rw [ite_eq_right hbig]
    have hlt : zNat < 20 * S_fast := Nat.lt_of_not_ge hbig
    have hq_le : (zNat + 65535) / 65536 ≤ S_fast := by
      unfold S_fast at hlt ⊢
      omega
    have hceil_nat : zNat ≤ ((zNat + 65535) / 65536) * 65536 := by
      have hd := Nat.div_add_mod (zNat + 65535) 65536
      have hm := Nat.mod_lt (zNat + 65535) (by norm_num : 0 < 65536)
      rw [mul_comm]
      omega
    have hceilR : (zNat : ℝ) ≤ (((zNat + 65535) / 65536 : ℕ) : ℝ) * 65536 := by
      exact_mod_cast hceil_nat
    have hbase : ((S_fast - (zNat + 65535) / 65536 : ℕ) : ℝ) / (S_fast : ℝ) ≤
        Real.exp (-z / 65536) := by
      rw [Nat.cast_sub hq_le, sub_div, div_self S_fast_ne_zero]
      have h1 : z / 65536 ≤ (((zNat + 65535) / 65536 : ℕ) : ℝ) / (S_fast : ℝ) := by
        calc z / 65536
            ≤ ((zNat : ℝ) / (S_fast : ℝ)) / 65536 := by linarith
          _ = (zNat : ℝ) / ((S_fast : ℝ) * 65536) := div_div _ _ _
          _ ≤ ((((zNat + 65535) / 65536 : ℕ) : ℝ) * 65536) / ((S_fast : ℝ) * 65536) :=
                div_le_div_of_nonneg_right hceilR (by positivity)
          _ = (((zNat + 65535) / 65536 : ℕ) : ℝ) / (S_fast : ℝ) := by
                field_simp [S_fast_ne_zero]
      have hexp := Real.add_one_le_exp (-z / 65536)
      linarith
    have hpow := pow2PowNat_sound 16 hbase
    refine hpow.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring

/-- Certified `Nat` lower bound on `S_fast * Real.sqrt (loNum / loDen)`. -/
def sqrtLowerNat (loNum loDen : ℕ) : ℕ :=
  Nat.sqrt ((loNum * S_fast * S_fast) / loDen)

lemma sqrtLowerNat_sound {loNum loDen : ℕ} (hden : 0 < loDen) :
    ((sqrtLowerNat loNum loDen : ℕ) : ℝ) / (S_fast : ℝ) ≤ Real.sqrt ((loNum : ℝ) / (loDen : ℝ)) := by
  have hdenR : (0 : ℝ) < (loDen : ℝ) := Nat.cast_pos.mpr hden
  have h1 : sqrtLowerNat loNum loDen * sqrtLowerNat loNum loDen ≤ (loNum * S_fast * S_fast) / loDen := by
    unfold sqrtLowerNat
    rw [← sq]
    exact Nat.sqrt_le' _
  have h2 : ((loNum * S_fast * S_fast) / loDen) * loDen ≤ loNum * S_fast * S_fast :=
    Nat.div_mul_le_self _ _
  have h3 : (sqrtLowerNat loNum loDen) ^ 2 * loDen ≤ loNum * S_fast * S_fast := by
    rw [sq]
    exact (Nat.mul_le_mul_right loDen h1).trans h2
  have h3R : ((sqrtLowerNat loNum loDen : ℕ) : ℝ) ^ 2 * (loDen : ℝ) ≤
      (loNum : ℝ) * (S_fast : ℝ) * (S_fast : ℝ) := by
    exact_mod_cast h3
  have hsq : (((sqrtLowerNat loNum loDen : ℕ) : ℝ) / (S_fast : ℝ)) ^ 2 ≤
      (loNum : ℝ) / (loDen : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (pow_pos S_fast_pos 2) hdenR]
    linarith [h3R]
  exact Real.le_sqrt_of_sq_le hsq

lemma rGrid_eq_nat_div (j : Fin M_grid) :
    rGrid j = (2 * ((264 - (j.val + 1) : ℕ) : ℝ)) / (3 * ((j.val + 1 : ℕ) : ℝ)) := by
  rw [rGrid_eq j, xGrid, xGridQ]
  have hm : ((j.succ : Fin (M_grid + 1)) : ℚ) = ((j.val + 1 : ℕ) : ℚ) := by
    simp [Fin.val_succ]
  have hM : ((M_grid + M_grid / 10 : ℕ) : ℚ) = 264 := by norm_num [M_grid]
  have hj_le263 : j.val ≤ 263 := by
    have h := j.isLt
    unfold M_grid at h
    omega
  rw [hm, hM]
  push_cast
  have hsub : (264 : ℝ) - ((j.val : ℝ) + 1) = ((263 - j.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj_le263]
    push_cast
    ring
  rw [hsub]
  have hpos1 : (0 : ℝ) < 3 * ((j.val : ℝ) + 1) := by positivity
  have hpos2 : (0 : ℝ) < 2 * ((263 - j.val : ℕ) : ℝ) := by
    have hj := j.isLt
    unfold M_grid at hj
    have : 0 < 263 - j.val := by omega
    positivity
  field_simp [hpos1.ne', hpos2.ne']

/-- Certified `Nat` upper bound on `S_fast * (hiNum / hiDen) * (rGrid j)^2 / 2`. -/
def zNatUpper (hiNum hiDen j : ℕ) : ℕ :=
  let m := j + 1
  let c := 264 - m
  let num := 2 * hiNum * c * c * S_fast
  let den := 9 * hiDen * m * m
  (num + den - 1) / den

lemma zNatUpper_sound {hiNum hiDen : ℕ} (hden : 0 < hiDen) (j : Fin M_grid) :
    ((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid j) ^ 2 / 2 ≤
      ((zNatUpper hiNum hiDen j.val : ℕ) : ℝ) / (S_fast : ℝ) := by
  let m := j.val + 1
  let c := 264 - m
  let num := 2 * hiNum * c * c * S_fast
  let den := 9 * hiDen * m * m
  have hm_pos : 0 < m := Nat.succ_pos j.val
  have hden_pos : 0 < den := by dsimp [den]; positivity
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
  have hceil : num ≤ zNatUpper hiNum hiDen j.val * den := by
    change num ≤ ((num + den - 1) / den) * den
    have hd := Nat.div_add_mod (num + den - 1) den
    have hm := Nat.mod_lt (num + den - 1) hden_pos
    rw [mul_comm ((num + den - 1) / den) den]
    omega
  have hceilR : (num : ℝ) ≤ ((zNatUpper hiNum hiDen j.val : ℕ) : ℝ) * (den : ℝ) := by
    exact_mod_cast hceil
  have hval_eq : ((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid j) ^ 2 / 2 =
      (num : ℝ) / ((den : ℝ) * (S_fast : ℝ)) := by
    rw [rGrid_eq_nat_div j]
    dsimp [num, den, c, m]
    push_cast
    have hmR : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
    have hhiR : (0 : ℝ) < (hiDen : ℝ) := Nat.cast_pos.mpr hden
    field_simp [hmR.ne', hhiR.ne', S_fast_ne_zero]
    rw [mul_div_cancel_right₀ _ S_fast_ne_zero]
    ring
  rw [hval_eq, div_le_div_iff₀ (mul_pos hdenR S_fast_pos) S_fast_pos]
  calc (num : ℝ) * (S_fast : ℝ)
      ≤ (((zNatUpper hiNum hiDen j.val : ℕ) : ℝ) * (den : ℝ)) * (S_fast : ℝ) :=
          mul_le_mul_of_nonneg_right hceilR S_fast_pos.le
    _ = ((zNatUpper hiNum hiDen j.val : ℕ) : ℝ) * ((den : ℝ) * (S_fast : ℝ)) := by ring

def r2SumFast : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | bx :: bxs, hiNum, hiDen, j =>
    let term := if bx == 0 then 0 else (bx * expLowerNat (zNatUpper hiNum hiDen j)) / S_fast
    term + r2SumFast bxs hiNum hiDen (j + 1)

lemma r2SumFast_sound {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    {hiNum hiDen : ℕ} (hden : 0 < hiDen) :
    ∀ (bxs : List ℕ) (start : ℕ), start + bxs.length = M_grid →
      (∀ k : Fin M_grid, start ≤ k.val →
        ((bxs.getD (k.val - start) 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
          b k * (xGrid k.succ / Real.sqrt (2 * Real.pi))) →
      ((r2SumFast bxs hiNum hiDen start : ℕ) : ℝ) / (S_fast : ℝ) ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin M_grid => start ≤ k.val),
          b k * (xGrid k.succ / Real.sqrt (2 * Real.pi)) *
            Real.exp (-((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid k) ^ 2 / 2) := by
  intro bxs
  induction bxs with
  | nil =>
    intro start hlen _
    have h_empty : Finset.univ.filter (fun k : Fin M_grid => start ≤ k.val) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
      have := k.isLt
      simp only [List.length_nil, add_zero] at hlen
      omega
    rw [r2SumFast, h_empty, Finset.sum_empty, Nat.cast_zero, zero_div]
  | cons bx bxs ih =>
    intro start hlen hget
    have hstart_lt : start < M_grid := by
      simp only [List.length_cons] at hlen
      omega
    let k₀ : Fin M_grid := ⟨start, hstart_lt⟩
    have hlen' : start + 1 + bxs.length = M_grid := by
      simp only [List.length_cons] at hlen
      omega
    have hget_tail : ∀ k : Fin M_grid, start + 1 ≤ k.val →
        ((bxs.getD (k.val - (start + 1)) 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
          b k * (xGrid k.succ / Real.sqrt (2 * Real.pi)) := by
      intro k hk
      have hk' := hget k (by omega)
      have hsub : k.val - start = (k.val - (start + 1)) + 1 := by omega
      rw [hsub] at hk'
      simpa [List.getD_cons_succ] using hk'
    have hterm_le :
        ((if bx == 0 then 0 else (bx * expLowerNat (zNatUpper hiNum hiDen start)) / S_fast : ℕ) : ℝ) /
            (S_fast : ℝ) ≤
          b k₀ * (xGrid k₀.succ / Real.sqrt (2 * Real.pi)) *
            Real.exp (-((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid k₀) ^ 2 / 2) := by
      have hk0_bx : ((bx : ℕ) : ℝ) / (S_fast : ℝ) ≤
          b k₀ * (xGrid k₀.succ / Real.sqrt (2 * Real.pi)) := by
        have h := hget k₀ le_rfl
        simpa [k₀] using h
      have hnn : 0 ≤ b k₀ * (xGrid k₀.succ / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid k₀) ^ 2 / 2) :=
        mul_nonneg (mul_nonneg (hb k₀) (div_nonneg (xGrid_succ_pos k₀).le (Real.sqrt_nonneg _)))
          (Real.exp_pos _).le
      by_cases hbx0 : bx = 0
      · simp only [beq_iff_eq, hbx0, ↓reduceIte, Nat.cast_zero, zero_div]
        exact hnn
      · simp only [beq_iff_eq, hbx0, ↓reduceIte]
        have hprod_nat :
            (((bx * expLowerNat (zNatUpper hiNum hiDen start)) / S_fast : ℕ) : ℝ) * (S_fast : ℝ) ≤
              (bx : ℝ) * (expLowerNat (zNatUpper hiNum hiDen start) : ℝ) := by
          have h := Nat.div_mul_le_self (bx * expLowerNat (zNatUpper hiNum hiDen start)) S_fast
          exact_mod_cast h
        have hexp_le : ((expLowerNat (zNatUpper hiNum hiDen start) : ℕ) : ℝ) / (S_fast : ℝ) ≤
            Real.exp (-((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid k₀) ^ 2 / 2) := by
          have h := expLowerNat_sound (zNatUpper_sound (hiNum := hiNum) hden k₀)
          convert h using 2
          ring
        calc (((bx * expLowerNat (zNatUpper hiNum hiDen start)) / S_fast : ℕ) : ℝ) / (S_fast : ℝ)
            = ((((bx * expLowerNat (zNatUpper hiNum hiDen start)) / S_fast : ℕ) : ℝ) * (S_fast : ℝ)) /
                ((S_fast : ℝ) * (S_fast : ℝ)) := by field_simp [S_fast_ne_zero]
          _ ≤ ((bx : ℝ) * (expLowerNat (zNatUpper hiNum hiDen start) : ℝ)) /
                ((S_fast : ℝ) * (S_fast : ℝ)) :=
                div_le_div_of_nonneg_right hprod_nat (mul_pos S_fast_pos S_fast_pos).le
          _ = ((bx : ℝ) / (S_fast : ℝ)) *
                (((expLowerNat (zNatUpper hiNum hiDen start) : ℕ) : ℝ) / (S_fast : ℝ)) := by ring
          _ ≤ (b k₀ * (xGrid k₀.succ / Real.sqrt (2 * Real.pi))) *
                Real.exp (-((hiNum : ℝ) / (hiDen : ℝ)) * (rGrid k₀) ^ 2 / 2) :=
                mul_le_mul hk0_bx hexp_le
                  (div_nonneg (Nat.cast_nonneg _) S_fast_pos.le)
                  (mul_nonneg (hb k₀) (div_nonneg (xGrid_succ_pos k₀).le (Real.sqrt_nonneg _)))
    have hsplit : Finset.univ.filter (fun k : Fin M_grid => start ≤ k.val) =
        insert k₀ (Finset.univ.filter (fun k : Fin M_grid => start + 1 ≤ k.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
      omega
    have hnot_mem : k₀ ∉ Finset.univ.filter (fun k : Fin M_grid => start + 1 ≤ k.val) := by
      simp [k₀]
    dsimp [r2SumFast]
    rw [Nat.cast_add, add_div, hsplit, Finset.sum_insert hnot_mem]
    exact add_le_add hterm_le (ih (start + 1) hlen' hget_tail)

/-- Fast pure-`Nat` validator for a single Region II box `p = (lo, hi)`. -/
def checkR2BoxFastQ (bXNat : List ℕ) (targetNat : ℕ) (p : ℚ × ℚ) : Bool :=
  decide (0 < p.1.num) && decide (0 < p.2.num) &&
    decide (targetNat ≤
      (sqrtLowerNat p.1.num.toNat p.1.den *
        r2SumFast bXNat p.2.num.toNat p.2.den 0) / S_fast)

def checkR2ListFastQ (bXNat : List ℕ) (targetNat : ℕ) (boxes : List (ℚ × ℚ)) : Bool :=
  boxes.all (checkR2BoxFastQ bXNat targetNat)

lemma checkR2BoxFastQ_sound {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    {bXNat : List ℕ} (hlen : bXNat.length = M_grid)
    (hbX : ∀ j : Fin M_grid, ((bXNat.getD j.val 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
      b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)))
    {targetNat : ℕ} (htarget : JDeriv b 1 ≤ (targetNat : ℝ) / (S_fast : ℝ))
    {p : ℚ × ℚ} (hok : checkR2BoxFastQ bXNat targetNat p = true) :
    0 < (p.1 : ℝ) ∧ JDeriv b 1 ≤ JDerivBoxLower b (p.1 : ℝ) (p.2 : ℝ) := by
  unfold checkR2BoxFastQ at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h1pos, h2pos⟩, hle⟩ := hok
  have hp1_eq : (p.1 : ℝ) = ((p.1.num.toNat : ℕ) : ℝ) / (p.1.den : ℝ) := by
    rw [Rat.cast_def]
    have h := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg h1pos.le)
    rw [← h, Int.cast_natCast]
  have hp2_eq : (p.2 : ℝ) = ((p.2.num.toNat : ℕ) : ℝ) / (p.2.den : ℝ) := by
    rw [Rat.cast_def]
    have h := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg h2pos.le)
    rw [← h, Int.cast_natCast]
  have hp1_pos : 0 < (p.1 : ℝ) := by
    rw [hp1_eq]
    have hn : (0 : ℝ) < (p.1.num.toNat : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd : (0 : ℝ) < (p.1.den : ℝ) := Nat.cast_pos.mpr p.1.den_pos
    exact div_pos hn hd
  refine ⟨hp1_pos, ?_⟩
  have hsq : ((sqrtLowerNat p.1.num.toNat p.1.den : ℕ) : ℝ) / (S_fast : ℝ) ≤ Real.sqrt (p.1 : ℝ) := by
    rw [hp1_eq]
    exact sqrtLowerNat_sound p.1.den_pos
  have hsum : ((r2SumFast bXNat p.2.num.toNat p.2.den 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
      ∑ j : Fin M_grid, b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) *
        Real.exp (-(p.2 : ℝ) * (rGrid j) ^ 2 / 2) := by
    rw [hp2_eq]
    have h := r2SumFast_sound hb (hiNum := p.2.num.toNat) p.2.den_pos bXNat 0
      (by simpa using hlen) (fun k _ => by simpa using hbX k)
    have hfilt : (Finset.univ.filter fun k : Fin M_grid => 0 ≤ k.val) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ => Nat.zero_le k.val
    rwa [hfilt] at h
  have hprod_nat :
      (((sqrtLowerNat p.1.num.toNat p.1.den * r2SumFast bXNat p.2.num.toNat p.2.den 0) / S_fast : ℕ) : ℝ) *
          (S_fast : ℝ) ≤
        ((sqrtLowerNat p.1.num.toNat p.1.den : ℕ) : ℝ) *
          ((r2SumFast bXNat p.2.num.toNat p.2.den 0 : ℕ) : ℝ) := by
    have h := Nat.div_mul_le_self
      (sqrtLowerNat p.1.num.toNat p.1.den * r2SumFast bXNat p.2.num.toNat p.2.den 0) S_fast
    exact_mod_cast h
  have hmid : (targetNat : ℝ) / (S_fast : ℝ) ≤
      (((sqrtLowerNat p.1.num.toNat p.1.den : ℕ) : ℝ) / (S_fast : ℝ)) *
        (((r2SumFast bXNat p.2.num.toNat p.2.den 0 : ℕ) : ℝ) / (S_fast : ℝ)) := by
    calc (targetNat : ℝ) / (S_fast : ℝ)
        ≤ (((sqrtLowerNat p.1.num.toNat p.1.den * r2SumFast bXNat p.2.num.toNat p.2.den 0) / S_fast : ℕ) : ℝ) /
            (S_fast : ℝ) := div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) S_fast_pos.le
      _ = ((((sqrtLowerNat p.1.num.toNat p.1.den * r2SumFast bXNat p.2.num.toNat p.2.den 0) / S_fast : ℕ) : ℝ) *
            (S_fast : ℝ)) / ((S_fast : ℝ) * (S_fast : ℝ)) := by field_simp [S_fast_ne_zero]
      _ ≤ (((sqrtLowerNat p.1.num.toNat p.1.den : ℕ) : ℝ) *
            ((r2SumFast bXNat p.2.num.toNat p.2.den 0 : ℕ) : ℝ)) / ((S_fast : ℝ) * (S_fast : ℝ)) :=
            div_le_div_of_nonneg_right hprod_nat (mul_pos S_fast_pos S_fast_pos).le
      _ = (((sqrtLowerNat p.1.num.toNat p.1.den : ℕ) : ℝ) / (S_fast : ℝ)) *
            (((r2SumFast bXNat p.2.num.toNat p.2.den 0 : ℕ) : ℝ) / (S_fast : ℝ)) := by ring
  unfold JDerivBoxLower
  exact htarget.trans (hmid.trans (mul_le_mul hsq hsum
    (div_nonneg (Nat.cast_nonneg _) S_fast_pos.le) (Real.sqrt_nonneg _)))

lemma checkR2ListFastQ_sound {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    {bXNat : List ℕ} (hlen : bXNat.length = M_grid)
    (hbX : ∀ j : Fin M_grid, ((bXNat.getD j.val 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
      b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)))
    {targetNat : ℕ} (htarget : JDeriv b 1 ≤ (targetNat : ℝ) / (S_fast : ℝ))
    {boxes : List (ℚ × ℚ)} (hok : checkR2ListFastQ bXNat targetNat boxes = true) :
    ∀ p ∈ boxes, 0 < (p.1 : ℝ) ∧ JDeriv b 1 ≤ JDerivBoxLower b (p.1 : ℝ) (p.2 : ℝ) := by
  intro p hp
  exact checkR2BoxFastQ_sound hb hlen hbX htarget (List.all_eq_true.mp hok p hp)

end KomlosConjecture.Numeric.Cert.R2FastTheory

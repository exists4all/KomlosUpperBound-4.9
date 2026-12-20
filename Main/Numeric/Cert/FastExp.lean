import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Numeric.Cert.FastExp

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals

/-!
# Fast Certified Negative Exponential (`exp (-z)`)

This module provides a fast, squaring-free interval enclosure `expNegSmall` for
`Real.exp (-z)` when `0 ≤ z ≤ 1 / 2` using a 26-term alternating Horner bracket
(`expHorner`), together with a unified dispatcher `expNegFast`:
- for `80 ≤ z` (`80 * Q_den ≤ I.lo`), returns `{ lo := 0, hi := 1 }` in 1 step;
- for `z ≤ 1 / 2` (`2 * I.hi ≤ Q_den`), uses `expNegSmall I` (no `sq8` overhead,
  with Taylor remainder `(1 / 2) ^ 25 / 25! < 2 * 10 ^ (-33) < 1 / Q_den`);
- otherwise, falls back to `IntervalTranscendentals.expNegInterval I` clamped to `[0, 1]`.
-/

section Helpers

private def divNat (I : Interval) (d : ℕ) : Interval :=
  { lo := floorDiv I.lo d, hi := ceilDiv I.hi d }

private lemma divNat_sound {I : Interval} {x : ℝ} {d : ℕ}
    (hd : 0 < d) (hx : Contains I x) :
    Contains (divNat I d) (x / d) := by
  have hd_int : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · change (floorDiv I.lo d : ℝ) / (Q_den : ℝ) ≤ x / (d : ℝ)
    rw [div_le_div_iff₀ Q_den_pos hdR]
    have hfloor : (floorDiv I.lo d : ℝ) * (d : ℝ) ≤ (I.lo : ℝ) := by
      simpa only [Int.cast_natCast] using floorDiv_sound I.lo d hd_int
    exact hfloor.trans ((div_le_iff₀ Q_den_pos).mp hx.1)
  · change x / (d : ℝ) ≤ (ceilDiv I.hi d : ℝ) / (Q_den : ℝ)
    rw [div_le_div_iff₀ hdR Q_den_pos]
    have hceil : (I.hi : ℝ) ≤ (ceilDiv I.hi d : ℝ) * (d : ℝ) := by
      simpa only [Int.cast_natCast] using ceilDiv_sound I.hi d hd_int
    exact ((le_div_iff₀ Q_den_pos).mp hx.2).trans hceil

private noncomputable def expNegPartial (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-u) ^ k / (k.factorial : ℝ)

private noncomputable def expNegRem (m : ℕ) (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, (u - t) ^ m / (m.factorial : ℝ) * Real.exp (-t)

private lemma expNegRem_zero (u : ℝ) : expNegRem 0 u = 1 - Real.exp (-u) := by
  have hcongr : expNegRem 0 u = ∫ t in (0 : ℝ)..u, Real.exp (-t) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-t)) t := by
    intro t _
    have hexp : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    rw [show (Real.exp (-t) : ℝ) = -(Real.exp (-t) * (-1)) by ring]
    exact hexp.fun_neg
  have hcont : Continuous (fun t : ℝ => Real.exp (-t)) :=
    Real.continuous_exp.comp continuous_neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u)
  simp only [neg_zero, Real.exp_zero] at hftc
  linarith

private lemma expNegRem_succ (m : ℕ) (u : ℝ) :
    expNegRem (m + 1) u = u ^ (m + 1) / ((m + 1).factorial : ℝ) - expNegRem m u := by
  let f : ℝ → ℝ := fun t => (u - t) ^ (m + 1) / ((m + 1).factorial : ℝ)
  let f' : ℝ → ℝ := fun t => -((u - t) ^ m / (m.factorial : ℝ))
  let g : ℝ → ℝ := fun t => -Real.exp (-t)
  let g' : ℝ → ℝ := fun t => Real.exp (-t)
  have hf : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt f (f' t) t := by
    intro t _
    have hsub : HasDerivAt (fun x => u - x) (-1) t := (hasDerivAt_id' t).const_sub u
    have hpow : HasDerivAt (fun x => (u - x) ^ (m + 1))
        (↑(m + 1) * (u - t) ^ (m + 1 - 1) * (-1)) t := hsub.fun_pow (m + 1)
    have hdiv := hpow.div_const ((m + 1).factorial : ℝ)
    have hderiv_eq : (↑(m + 1) * (u - t) ^ (m + 1 - 1) * (-1)) / ((m + 1).factorial : ℝ) = f' t := by
      dsimp [f']
      rw [Nat.factorial_succ]
      push_cast
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hfac]
    rw [← hderiv_eq]
    exact hdiv
  have hg : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt g (g' t) t := by
    intro t _
    have hexp : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id' t).neg.exp
    have hderiv_eq : -(Real.exp (-t) * (-1)) = g' t := by
      dsimp [g']
      ring
    rw [← hderiv_eq]
    exact hexp.fun_neg
  have hf'_cont : Continuous f' :=
    (((continuous_const.sub continuous_id).pow m).div_const _).neg
  have hg'_cont : Continuous g' :=
    Real.continuous_exp.comp continuous_neg
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hf hg (hf'_cont.intervalIntegrable 0 u) (hg'_cont.intervalIntegrable 0 u)
  have hfu : f u = 0 := by
    dsimp [f]
    rw [sub_self, zero_pow (Nat.succ_ne_zero m), zero_div]
  have hf0 : f 0 = u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    dsimp [f]
    rw [sub_zero]
  have hg0 : g 0 = -1 := by
    dsimp [g]
    simp
  have hlhs : ∫ t in (0 : ℝ)..u, f t * g' t = expNegRem (m + 1) u := rfl
  have hrhs : ∫ t in (0 : ℝ)..u, f' t * g t = expNegRem m u := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [f', g]
    ring
  rw [hlhs, hrhs, hfu, zero_mul, hf0, hg0] at hibp
  linarith

private lemma expNegRem_nonneg {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ expNegRem m u := by
  refine intervalIntegral.integral_nonneg hu fun t ht => ?_
  have hut : 0 ≤ u - t := sub_nonneg.mpr ht.2
  positivity

private lemma exp_neg_eq_partial_add_rem (m : ℕ) (u : ℝ) :
    Real.exp (-u) = expNegPartial (m + 1) u + (-1 : ℝ) ^ (m + 1) * expNegRem m u := by
  induction m with
  | zero =>
    rw [expNegRem_zero]
    simp [expNegPartial]
  | succ m ih =>
    have hsum : expNegPartial (m + 2) u =
        expNegPartial (m + 1) u + (-u) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      simp [expNegPartial, Finset.sum_range_succ]
    have hneg : (-u) ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * u ^ (m + 1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : ℝ) ^ (m + 2) = -((-1 : ℝ) ^ (m + 1)) := by
      rw [pow_succ]
      ring
    rw [hsum, expNegRem_succ m u, ih, hneg, hpow]
    ring

end Helpers

/-- Horner evaluation of the alternating Taylor remainder series for `exp (-u)`. -/
def expHorner (U : Interval) (k steps : ℕ) : Interval :=
  match steps with
  | 0 => ofInt 1
  | steps + 1 =>
    sub (ofInt 1) (divNat (mul U (expHorner U (k + 1) steps)) (k + 1))

lemma expHorner_sound {U : Interval} {u : ℝ} (hu : Contains U u) :
    ∀ steps k : ℕ,
      Contains (expHorner U k steps)
        (∑ j ∈ Finset.range (steps + 1),
          (-u) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)) := by
  intro steps
  induction steps with
  | zero =>
    intro k
    have heq : (∑ j ∈ Finset.range (0 + 1),
        (-u) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ)) = ((1 : ℤ) : ℝ) := by
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      simp [hfac]
    rw [heq]
    exact ofInt_sound 1
  | succ steps ih =>
    intro k
    dsimp [expHorner]
    have hrec := ih (k + 1)
    have hmul := mul_sound hu hrec
    have hdiv := divNat_sound (Nat.succ_pos k) hmul
    have hsub := sub_sound (ofInt_sound 1) hdiv
    have heq : ((1 : ℤ) : ℝ) -
        (u * ∑ j ∈ Finset.range (steps + 1),
          (-u) ^ j * ((k + 1).factorial : ℝ) / ((k + 1 + j).factorial : ℝ)) /
          ((k + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (steps + 1 + 1),
          (-u) ^ j * (k.factorial : ℝ) / ((k + j).factorial : ℝ) := by
      conv_rhs => rw [Finset.sum_range_succ', add_comm]
      have h0 : (-u) ^ 0 * (k.factorial : ℝ) / ((k + 0).factorial : ℝ) = ((1 : ℤ) : ℝ) := by
        have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
        simp [hfac]
      rw [h0, sub_eq_add_neg]
      congr 1
      rw [← neg_div, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hidx : k + (j + 1) = k + 1 + j := by omega
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hden : ((k + 1 + j).factorial : ℝ) ≠ 0 := by positivity
      rw [hidx, pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hk1, hden]
    rw [← heq]
    exact hsub

/-- Point enclosure for `exp (-n / Q_den)` using a 26-term / 25-term alternating bracket. -/
def expNegSmallPoint (n : ℤ) : Interval :=
  let U : Interval := { lo := n, hi := n }
  { lo := max 0 (expHorner U 0 25).lo, hi := min Q_den (expHorner U 0 24).hi }

lemma expNegSmallPoint_sound {n : ℤ} (hn : 0 ≤ n) :
    Contains (expNegSmallPoint n) (Real.exp (-(n : ℝ) / Q_den)) := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hn
  let u : ℝ := (n : ℝ) / Q_den
  have hu0 : 0 ≤ u := div_nonneg hnR Q_den_pos.le
  let U : Interval := { lo := n, hi := n }
  have hU : Contains U u := ⟨le_rfl, le_rfl⟩
  have h26 := expHorner_sound hU 25 0
  have h25 := expHorner_sound hU 24 0
  have h26_eq :
      ∑ j ∈ Finset.range 26, (-u) ^ j * (Nat.factorial 0 : ℝ) / ((0 + j).factorial : ℝ) =
        expNegPartial 26 u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have h25_eq :
      ∑ j ∈ Finset.range 25, (-u) ^ j * (Nat.factorial 0 : ℝ) / ((0 + j).factorial : ℝ) =
        expNegPartial 25 u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [h26_eq] at h26
  rw [h25_eq] at h25
  have hrem25 := exp_neg_eq_partial_add_rem 25 u
  have hrem24 := exp_neg_eq_partial_add_rem 24 u
  have hlo_exp : expNegPartial 26 u ≤ Real.exp (-u) := by
    have hpos : 0 ≤ expNegRem 25 u := expNegRem_nonneg hu0
    have hpow : (-1 : ℝ) ^ (25 + 1) = 1 := by norm_num
    rw [show (25 + 1 : ℕ) = 26 by rfl, hpow, one_mul] at hrem25
    linarith
  have hhi_exp : Real.exp (-u) ≤ expNegPartial 25 u := by
    have hpos : 0 ≤ expNegRem 24 u := expNegRem_nonneg hu0
    have hpow : (-1 : ℝ) ^ (24 + 1) = -1 := by norm_num
    rw [show (24 + 1 : ℕ) = 25 by rfl, hpow] at hrem24
    linarith
  have hexp_nonneg : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hexp_le_one : Real.exp (-u) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  rw [neg_div]
  constructor
  · change ((max 0 (expHorner U 0 25).lo : ℤ) : ℝ) / (Q_den : ℝ) ≤ Real.exp (-u)
    by_cases hmax : 0 ≤ (expHorner U 0 25).lo
    · rw [max_eq_right hmax]
      exact h26.1.trans hlo_exp
    · rw [max_eq_left (le_of_not_ge hmax)]
      simpa only [Int.cast_zero, zero_div] using hexp_nonneg
  · change Real.exp (-u) ≤ ((min (Q_den : ℤ) (expHorner U 0 24).hi : ℤ) : ℝ) / (Q_den : ℝ)
    by_cases hmin : (expHorner U 0 24).hi ≤ (Q_den : ℤ)
    · rw [min_eq_right hmin]
      exact hhi_exp.trans h25.2
    · rw [min_eq_left (le_of_not_ge hmin)]
      simpa only [Int.cast_natCast, div_self Q_den_ne_zero] using hexp_le_one

/-- Squaring-free interval enclosure for `exp (-z)` (tight when `0 ≤ z ≤ 1 / 2`). -/
def expNegSmall (I : Interval) : Interval :=
  { lo := (expNegSmallPoint I.hi).lo, hi := (expNegSmallPoint I.lo).hi }

lemma expNegSmall_sound {I : Interval} {z : ℝ} (hlo : 0 ≤ I.lo) (hz : Contains I z) :
    Contains (expNegSmall I) (Real.exp (-z)) := by
  have hz0 : 0 ≤ z := contains_nonneg_of_lo_nonneg hlo hz
  have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by
    have hmul : 0 ≤ ((I.hi : ℝ) / (Q_den : ℝ)) * (Q_den : ℝ) :=
      mul_nonneg (hz0.trans hz.2) Q_den_pos.le
    rwa [div_mul_cancel₀ _ Q_den_ne_zero] at hmul
  have hhi : 0 ≤ I.hi := by
    rw [← Int.cast_zero] at hhiR
    exact Int.cast_le.mp hhiR
  have hs_hi := expNegSmallPoint_sound hhi
  have hs_lo := expNegSmallPoint_sound hlo
  have hle1 : Real.exp (-(I.hi : ℝ) / Q_den) ≤ Real.exp (-z) := by
    rw [Real.exp_le_exp, neg_div]
    linarith [hz.2]
  have hle2 : Real.exp (-z) ≤ Real.exp (-(I.lo : ℝ) / Q_den) := by
    rw [Real.exp_le_exp, neg_div]
    linarith [hz.1]
  exact ⟨hs_hi.1.trans hle1, hle2.trans hs_lo.2⟩

/-- Fast dispatcher for `exp (-z)` on `[0, ∞)` combining large-tail, small-argument, and general paths. -/
def expNegFast (I : Interval) : Interval :=
  if 80 * (Q_den : ℤ) ≤ I.lo then { lo := 0, hi := 1 }
  else if 2 * I.hi ≤ (Q_den : ℤ) then expNegSmall I
  else
    let e := expNegInterval I
    { lo := max 0 e.lo, hi := min Q_den e.hi }

lemma expNegFast_sound {I : Interval} {z : ℝ} (hlo : 0 ≤ I.lo) (hz : Contains I z) :
    Contains (expNegFast I) (Real.exp (-z)) := by
  by_cases hlarge : 80 * (Q_den : ℤ) ≤ I.lo
  · simp only [expNegFast, hlarge, ↓reduceIte]
    have hz80 : (80 : ℝ) ≤ z := by
      have h1 : (80 : ℝ) ≤ (I.lo : ℝ) / (Q_den : ℝ) := by
        rw [le_div_iff₀ Q_den_pos]
        exact_mod_cast hlarge
      exact h1.trans hz.1
    have hexp_le := exp_neg_large_le hz80
    constructor
    · dsimp only
      rw [Int.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · dsimp only
      rw [Int.cast_one]
      exact hexp_le
  · by_cases hsmall : 2 * I.hi ≤ (Q_den : ℤ)
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      exact expNegSmall_sound hlo hz
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      have he := expNegInterval_sound hlo hz
      have hz0 : 0 ≤ z := contains_nonneg_of_lo_nonneg hlo hz
      have hexp_nonneg : 0 ≤ Real.exp (-z) := (Real.exp_pos _).le
      have hexp_le_one : Real.exp (-z) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      constructor
      · dsimp only
        by_cases hmax : 0 ≤ (expNegInterval I).lo
        · rw [max_eq_right hmax]
          exact he.1
        · rw [max_eq_left (le_of_not_ge hmax)]
          simpa only [Int.cast_zero, zero_div] using hexp_nonneg
      · dsimp only
        by_cases hmin : (expNegInterval I).hi ≤ (Q_den : ℤ)
        · rw [min_eq_right hmin]
          exact he.2
        · rw [min_eq_left (le_of_not_ge hmin)]
          simpa only [Int.cast_natCast, div_self Q_den_ne_zero] using hexp_le_one

lemma expNegFast_lo_nonneg (I : Interval) : 0 ≤ (expNegFast I).lo := by
  by_cases hlarge : 80 * (Q_den : ℤ) ≤ I.lo
  · simp only [expNegFast, hlarge, ↓reduceIte]
    exact le_rfl
  · by_cases hsmall : 2 * I.hi ≤ (Q_den : ℤ)
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      dsimp only [expNegSmall, expNegSmallPoint]
      exact le_max_left _ _
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      exact le_max_left _ _

lemma expNegFast_hi_le_one (I : Interval) : (expNegFast I).hi ≤ (Q_den : ℤ) := by
  by_cases hlarge : 80 * (Q_den : ℤ) ≤ I.lo
  · simp only [expNegFast, hlarge, ↓reduceIte]
    norm_num [Q_den]
  · by_cases hsmall : 2 * I.hi ≤ (Q_den : ℤ)
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      dsimp only [expNegSmall, expNegSmallPoint]
      exact min_le_left _ _
    · simp only [expNegFast, hlarge, ↓reduceIte, hsmall]
      exact min_le_left _ _

end KomlosConjecture.Numeric.Cert.FastExp

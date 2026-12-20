import Main.Numeric.Interval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KomlosConjecture.Numeric.IntervalTranscendentals

open KomlosConjecture.Numeric.Interval

/-!
# Certified Interval Enclosures for Transcendental Functions

This module provides certified `Interval` enclosures (using `Q_den = 10 ^ 32` from
`KomlosConjecture.Numeric.Interval`) for:
1. `Real.pi` via Machin's formula and alternating arctangent Taylor bounds;
2. `Real.exp (-z)` for `z ≥ 0` via argument reduction (`2 ^ 8 = 256`) and alternating Taylor
   bounds;
3. `-Real.log (1 - h)` for `0 ≤ h ≤ 4 / 5` via the `u = h / (2 - h)` integral transform;
4. The Gaussian integral `∫ t in 0..r, exp (-t ^ 2 / 2)` for `0 ≤ r ≤ 8`, and
   `g(t) = (t - 1) * exp (-t / 2)` for `t ≥ 0`.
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

private def ScaledContains (D : ℕ) (I : ℤ × ℤ) (x : ℝ) : Prop :=
  (I.1 : ℝ) / (D : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (D : ℝ)

private def sAdd (I J : ℤ × ℤ) : ℤ × ℤ :=
  (I.1 + J.1, I.2 + J.2)

private lemma sAdd_sound {D : ℕ} {I J : ℤ × ℤ} {x y : ℝ}
    (hx : ScaledContains D I x) (hy : ScaledContains D J y) :
    ScaledContains D (sAdd I J) (x + y) := by
  simp only [ScaledContains, sAdd, Int.cast_add, add_div]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private def sNeg (I : ℤ × ℤ) : ℤ × ℤ :=
  (-I.2, -I.1)

private lemma sNeg_sound {D : ℕ} {I : ℤ × ℤ} {x : ℝ}
    (hx : ScaledContains D I x) : ScaledContains D (sNeg I) (-x) := by
  simp only [ScaledContains, sNeg, Int.cast_neg, neg_div]
  constructor <;> linarith [hx.1, hx.2]

private def sDivNat (I : ℤ × ℤ) (d : ℕ) : ℤ × ℤ :=
  (floorDiv I.1 d, ceilDiv I.2 d)

private lemma sDivNat_sound {D : ℕ} (hD : 0 < D) {I : ℤ × ℤ} {x : ℝ} {d : ℕ}
    (hd : 0 < d) (hx : ScaledContains D I x) :
    ScaledContains D (sDivNat I d) (x / d) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hd_int : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · change (floorDiv I.1 d : ℝ) / (D : ℝ) ≤ x / (d : ℝ)
    rw [div_le_div_iff₀ hDR hdR]
    have hfloor : (floorDiv I.1 d : ℝ) * (d : ℝ) ≤ (I.1 : ℝ) := by
      simpa only [Int.cast_natCast] using floorDiv_sound I.1 d hd_int
    exact hfloor.trans ((div_le_iff₀ hDR).mp hx.1)
  · change x / (d : ℝ) ≤ (ceilDiv I.2 d : ℝ) / (D : ℝ)
    rw [div_le_div_iff₀ hdR hDR]
    have hceil : (I.2 : ℝ) ≤ (ceilDiv I.2 d : ℝ) * (d : ℝ) := by
      simpa only [Int.cast_natCast] using ceilDiv_sound I.2 d hd_int
    exact ((le_div_iff₀ hDR).mp hx.2).trans hceil

private lemma s_le_mul_of_mem {c l₁ u₁ l₂ u₂ a b : ℝ}
    (h1 : c ≤ l₁ * l₂) (h2 : c ≤ l₁ * u₂) (h3 : c ≤ u₁ * l₂) (h4 : c ≤ u₁ * u₂)
    (ha : l₁ ≤ a ∧ a ≤ u₁) (hb : l₂ ≤ b ∧ b ≤ u₂) : c ≤ a * b := by
  rcases le_total 0 b with hb0 | hb0
  · have hab : l₁ * b ≤ a * b := mul_le_mul_of_nonneg_right ha.1 hb0
    rcases le_total 0 l₁ with hl1 | hl1
    · exact h1.trans ((mul_le_mul_of_nonneg_left hb.1 hl1).trans hab)
    · exact h2.trans ((mul_le_mul_of_nonpos_left hb.2 hl1).trans hab)
  · have hab : u₁ * b ≤ a * b := mul_le_mul_of_nonpos_right ha.2 hb0
    rcases le_total 0 u₁ with hu1 | hu1
    · exact h3.trans ((mul_le_mul_of_nonneg_left hb.1 hu1).trans hab)
    · exact h4.trans ((mul_le_mul_of_nonpos_left hb.2 hu1).trans hab)

private lemma s_mul_le_of_mem {d l₁ u₁ l₂ u₂ a b : ℝ}
    (h1 : l₁ * l₂ ≤ d) (h2 : l₁ * u₂ ≤ d) (h3 : u₁ * l₂ ≤ d) (h4 : u₁ * u₂ ≤ d)
    (ha : l₁ ≤ a ∧ a ≤ u₁) (hb : l₂ ≤ b ∧ b ≤ u₂) : a * b ≤ d := by
  rcases le_total 0 b with hb0 | hb0
  · have hab : a * b ≤ u₁ * b := mul_le_mul_of_nonneg_right ha.2 hb0
    rcases le_total 0 u₁ with hu1 | hu1
    · exact hab.trans ((mul_le_mul_of_nonneg_left hb.2 hu1).trans h4)
    · exact hab.trans ((mul_le_mul_of_nonpos_left hb.1 hu1).trans h3)
  · have hab : a * b ≤ l₁ * b := mul_le_mul_of_nonpos_right ha.1 hb0
    rcases le_total 0 l₁ with hl1 | hl1
    · exact hab.trans ((mul_le_mul_of_nonneg_left hb.2 hl1).trans h2)
    · exact hab.trans ((mul_le_mul_of_nonpos_left hb.1 hl1).trans h1)

private def sMul (D : ℕ) (I J : ℤ × ℤ) : ℤ × ℤ :=
  let p1 := I.1 * J.1
  let p2 := I.1 * J.2
  let p3 := I.2 * J.1
  let p4 := I.2 * J.2
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  (floorDiv pmin D, ceilDiv pmax D)

private lemma sMul_sound {D : ℕ} (hD : 0 < D) {I J : ℤ × ℤ} {x y : ℝ}
    (hx : ScaledContains D I x) (hy : ScaledContains D J y) :
    ScaledContains D (sMul D I J) (x * y) := by
  have hDR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hD_int : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  let p1 := I.1 * J.1
  let p2 := I.1 * J.2
  let p3 := I.2 * J.1
  let p4 := I.2 * J.2
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  have ha : (I.1 : ℝ) ≤ x * (D : ℝ) ∧ x * (D : ℝ) ≤ (I.2 : ℝ) :=
    ⟨(div_le_iff₀ hDR).mp hx.1, (le_div_iff₀ hDR).mp hx.2⟩
  have hb : (J.1 : ℝ) ≤ y * (D : ℝ) ∧ y * (D : ℝ) ≤ (J.2 : ℝ) :=
    ⟨(div_le_iff₀ hDR).mp hy.1, (le_div_iff₀ hDR).mp hy.2⟩
  have hp1_min : (pmin : ℝ) ≤ (I.1 : ℝ) * (J.1 : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((min_le_left (min p1 p2) (min p3 p4)).trans (min_le_left p1 p2))
  have hp2_min : (pmin : ℝ) ≤ (I.1 : ℝ) * (J.2 : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((min_le_left (min p1 p2) (min p3 p4)).trans (min_le_right p1 p2))
  have hp3_min : (pmin : ℝ) ≤ (I.2 : ℝ) * (J.1 : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((min_le_right (min p1 p2) (min p3 p4)).trans (min_le_left p3 p4))
  have hp4_min : (pmin : ℝ) ≤ (I.2 : ℝ) * (J.2 : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((min_le_right (min p1 p2) (min p3 p4)).trans (min_le_right p3 p4))
  have hp1_max : (I.1 : ℝ) * (J.1 : ℝ) ≤ (pmax : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((le_max_left p1 p2).trans (le_max_left (max p1 p2) (max p3 p4)))
  have hp2_max : (I.1 : ℝ) * (J.2 : ℝ) ≤ (pmax : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((le_max_right p1 p2).trans (le_max_left (max p1 p2) (max p3 p4)))
  have hp3_max : (I.2 : ℝ) * (J.1 : ℝ) ≤ (pmax : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((le_max_left p3 p4).trans (le_max_right (max p1 p2) (max p3 p4)))
  have hp4_max : (I.2 : ℝ) * (J.2 : ℝ) ≤ (pmax : ℝ) := by
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr ((le_max_right p3 p4).trans (le_max_right (max p1 p2) (max p3 p4)))
  have hmin_mul : (pmin : ℝ) ≤ (x * (D : ℝ)) * (y * (D : ℝ)) :=
    s_le_mul_of_mem hp1_min hp2_min hp3_min hp4_min ha hb
  have hmax_mul : (x * (D : ℝ)) * (y * (D : ℝ)) ≤ (pmax : ℝ) :=
    s_mul_le_of_mem hp1_max hp2_max hp3_max hp4_max ha hb
  constructor
  · change (floorDiv pmin D : ℝ) / (D : ℝ) ≤ x * y
    rw [div_le_iff₀ hDR]
    refine le_of_mul_le_mul_right ?_ hDR
    have hfloor : (floorDiv pmin D : ℝ) * (D : ℝ) ≤ (pmin : ℝ) := by
      simpa only [Int.cast_natCast] using floorDiv_sound pmin D hD_int
    calc (floorDiv pmin D : ℝ) * (D : ℝ)
        ≤ (pmin : ℝ) := hfloor
      _ ≤ (x * (D : ℝ)) * (y * (D : ℝ)) := hmin_mul
      _ = (x * y * (D : ℝ)) * (D : ℝ) := by ring
  · change x * y ≤ (ceilDiv pmax D : ℝ) / (D : ℝ)
    rw [le_div_iff₀ hDR]
    refine le_of_mul_le_mul_right ?_ hDR
    have hceil : (pmax : ℝ) ≤ (ceilDiv pmax D : ℝ) * (D : ℝ) := by
      simpa only [Int.cast_natCast] using ceilDiv_sound pmax D hD_int
    calc (x * y * (D : ℝ)) * (D : ℝ)
        = (x * (D : ℝ)) * (y * (D : ℝ)) := by ring
      _ ≤ (pmax : ℝ) := hmax_mul
      _ ≤ (ceilDiv pmax D : ℝ) * (D : ℝ) := hceil

private def sDownscale (K : ℕ) (I : ℤ × ℤ) : Interval :=
  { lo := floorDiv I.1 K, hi := ceilDiv I.2 K }

private lemma sDownscale_sound {K : ℕ} (hK : 0 < K) {I : ℤ × ℤ} {x : ℝ}
    (hx : ScaledContains (Q_den * K) I x) :
    Contains (sDownscale K I) x := by
  have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK_int : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK
  constructor
  · change (floorDiv I.1 K : ℝ) / (Q_den : ℝ) ≤ x
    have h1 : (floorDiv I.1 K : ℝ) / (Q_den : ℝ) ≤ (I.1 : ℝ) / ((Q_den * K : ℕ) : ℝ) := by
      rw [Nat.cast_mul, div_le_div_iff₀ Q_den_pos (mul_pos Q_den_pos hKR)]
      have hfl : (floorDiv I.1 K : ℝ) * (K : ℝ) ≤ (I.1 : ℝ) := by
        simpa only [Int.cast_natCast] using floorDiv_sound I.1 K hK_int
      calc (floorDiv I.1 K : ℝ) * ((Q_den : ℝ) * (K : ℝ))
          = ((floorDiv I.1 K : ℝ) * (K : ℝ)) * (Q_den : ℝ) := by ring
        _ ≤ (I.1 : ℝ) * (Q_den : ℝ) := mul_le_mul_of_nonneg_right hfl Q_den_pos.le
    exact h1.trans hx.1
  · change x ≤ (ceilDiv I.2 K : ℝ) / (Q_den : ℝ)
    have h2 : (I.2 : ℝ) / ((Q_den * K : ℕ) : ℝ) ≤ (ceilDiv I.2 K : ℝ) / (Q_den : ℝ) := by
      rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos Q_den_pos hKR) Q_den_pos]
      have hce : (I.2 : ℝ) ≤ (ceilDiv I.2 K : ℝ) * (K : ℝ) := by
        simpa only [Int.cast_natCast] using ceilDiv_sound I.2 K hK_int
      calc (I.2 : ℝ) * (Q_den : ℝ)
          ≤ ((ceilDiv I.2 K : ℝ) * (K : ℝ)) * (Q_den : ℝ) :=
            mul_le_mul_of_nonneg_right hce Q_den_pos.le
        _ = (ceilDiv I.2 K : ℝ) * ((Q_den : ℝ) * (K : ℝ)) := by ring
    exact hx.2.trans h2

end Helpers

/-! ## 1. Pi via Machin's Formula -/

lemma machin_pi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
  have h : 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
    simpa only [one_div] using Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  linarith

private lemma geom_neg_sq_sum (t : ℝ) (n : ℕ) :
    (1 + t ^ 2) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k) =
      1 - (-1 : ℝ) ^ n * t ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma arctan_taylor_enclosure {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 5) (K : ℕ) :
    let S := ∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1);
    S ≤ Real.arctan x ∧ Real.arctan x ≤ S + x ^ (4 * K + 1) / (4 * K + 1) := by
  let _ := hx1
  intro S
  have harctan : Real.arctan x = ∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2) := by
    rw [integral_one_div_one_add_sq, Real.arctan_zero, sub_zero]
  have hpoly : ∀ t : ℝ, 1 / (1 + t ^ 2) =
      (∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k)) +
        t ^ (4 * K) / (1 + t ^ 2) := by
    intro t
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hgeom := geom_neg_sq_sum t (2 * K)
    have hpow : (-1 : ℝ) ^ (2 * K) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, one_mul, show 2 * (2 * K) = 4 * K by ring] at hgeom
    calc 1 / (1 + t ^ 2)
        = ((1 + t ^ 2) * ∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k) +
            t ^ (4 * K)) / (1 + t ^ 2) := by
          rw [hgeom]
          congr 1
          ring
      _ = (∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k)) +
            t ^ (4 * K) / (1 + t ^ 2) := by
          rw [add_div, mul_div_cancel_left₀ _ hden]
  let P : ℝ → ℝ := fun t => ∑ k ∈ Finset.range (2 * K), (-1 : ℝ) ^ k * t ^ (2 * k)
  let R : ℝ → ℝ := fun t => t ^ (4 * K) / (1 + t ^ 2)
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow (2 * k))
  have hR_cont : Continuous R :=
    (continuous_pow (4 * K)).div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  have h_congr : ∫ t in (0 : ℝ)..x, 1 / (1 + t ^ 2) = ∫ t in (0 : ℝ)..x, P t + R t :=
    intervalIntegral.integral_congr fun t _ => hpoly t
  rw [h_congr, intervalIntegral.integral_add (hP_cont.intervalIntegrable 0 x)
    (hR_cont.intervalIntegrable 0 x)] at harctan
  have hP_int : ∫ t in (0 : ℝ)..x, P t = S := by
    dsimp [P, S]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    · intro k _
      exact (continuous_const.mul (continuous_pow (2 * k))).intervalIntegrable 0 x
  have hR_nonneg : 0 ≤ ∫ t in (0 : ℝ)..x, R t := by
    refine intervalIntegral.integral_nonneg hx0 fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    dsimp [R]
    positivity
  have hR_le : ∫ t in (0 : ℝ)..x, R t ≤ ∫ t in (0 : ℝ)..x, t ^ (4 * K) := by
    refine intervalIntegral.integral_mono_on hx0 (hR_cont.intervalIntegrable 0 x)
      ((continuous_pow (4 * K)).intervalIntegrable 0 x) fun t ht => ?_
    have ht0 : 0 ≤ t := ht.1
    dsimp [R]
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg t])
  have hpow_int : ∫ t in (0 : ℝ)..x, t ^ (4 * K) = x ^ (4 * K + 1) / (4 * K + 1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  rw [hP_int] at harctan
  exact ⟨by linarith, by linarith⟩

private def arctanRecipAux (b : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | n + 1 =>
    let D : ℕ := Q_den * 10 ^ 4
    let d : ℤ := ((2 * n + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * n + 1)
    let term : ℤ × ℤ :=
      if n % 2 = 0 then (floorDiv D d, ceilDiv D d)
      else (-ceilDiv D d, -floorDiv D d)
    sAdd (arctanRecipAux b n) term

private lemma arctanRecipAux_sound (b : ℕ) (hb : 0 < b) (n : ℕ) :
    ScaledContains (Q_den * 10 ^ 4) (arctanRecipAux b n)
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * ((1 : ℝ) / b) ^ (2 * k + 1) / (2 * k + 1)) := by
  induction n with
  | zero =>
    simp [arctanRecipAux, ScaledContains]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine sAdd_sound ih ?_
    set D : ℕ := Q_den * 10 ^ 4
    set d : ℤ := ((2 * n + 1 : ℕ) : ℤ) * (b : ℤ) ^ (2 * n + 1)
    have hd_pos : 0 < d := by
      dsimp [d]
      positivity
    have hd_posR : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd_pos
    have hD_pos : (0 : ℝ) < (D : ℝ) := by
      dsimp [D]
      rw [Nat.cast_mul]
      exact mul_pos Q_den_pos (by norm_num)
    have hterm_val : (-1 : ℝ) ^ n * ((1 : ℝ) / (b : ℝ)) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) =
        (if n % 2 = 0 then (1 : ℝ) / (d : ℝ) else -((1 : ℝ) / (d : ℝ))) := by
      have hdR : (d : ℝ) = (2 * (n : ℝ) + 1) * (b : ℝ) ^ (2 * n + 1) := by
        dsimp [d]
        push_cast
        ring
      have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
      rw [hdR]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have hmod : (2 * m) % 2 = 0 := by omega
        have hpow : (-1 : ℝ) ^ (2 * m) = 1 := by
          rw [pow_mul]
          norm_num
        have hden : 2 * ((2 * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        simp only [hmod, ↓reduceIte]
        rw [hpow, div_pow, one_pow]
        push_cast
        field_simp [hbR, hden]
      · have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]
          norm_num
        have hden : 2 * ((2 * m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        simp only [hmod, ↓reduceIte]
        rw [hpow, div_pow, one_pow]
        push_cast
        field_simp [hbR, hden]
    rw [hterm_val]
    have hfl : (floorDiv D d : ℝ) / (D : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by
      rw [div_le_div_iff₀ hD_pos hd_posR, one_mul]
      simpa only [Int.cast_natCast] using floorDiv_sound D d hd_pos
    have hce : (1 : ℝ) / (d : ℝ) ≤ (ceilDiv D d : ℝ) / (D : ℝ) := by
      rw [div_le_div_iff₀ hd_posR hD_pos, one_mul]
      simpa only [Int.cast_natCast] using ceilDiv_sound D d hd_pos
    by_cases hmod : n % 2 = 0
    · simp only [hmod, ↓reduceIte, ScaledContains]
      exact ⟨hfl, hce⟩
    · simp only [hmod, ↓reduceIte, ScaledContains, Int.cast_neg, neg_div]
      exact ⟨neg_le_neg hce, neg_le_neg hfl⟩

def piInterval : Interval :=
  let a5 := arctanRecipAux 5 26
  let a239 := arctanRecipAux 239 26
  let loScaled : ℤ := 16 * a5.1 - 4 * (a239.2 + 1)
  let hiScaled : ℤ := 16 * (a5.2 + 1) - 4 * a239.1
  sDownscale (10 ^ 4) (loScaled, hiScaled)

lemma piInterval_sound : Contains piInterval Real.pi := by
  let D : ℕ := Q_den * 10 ^ 4
  let a5 := arctanRecipAux 5 26
  let a239 := arctanRecipAux 239 26
  have ha5_sum : ScaledContains D a5
      (∑ k ∈ Finset.range (2 * 13), (-1 : ℝ) ^ k * (1 / 5 : ℝ) ^ (2 * k + 1) / (2 * k + 1)) := by
    have h := arctanRecipAux_sound 5 (by norm_num) 26
    simpa only [D, a5, show (2 * 13 : ℕ) = 26 by rfl, Nat.cast_ofNat] using h
  have ha239_sum : ScaledContains D a239
      (∑ k ∈ Finset.range (2 * 13), (-1 : ℝ) ^ k * (1 / 239 : ℝ) ^ (2 * k + 1) / (2 * k + 1)) := by
    have h := arctanRecipAux_sound 239 (by norm_num) 26
    simpa only [D, a239, show (2 * 13 : ℕ) = 26 by rfl, Nat.cast_ofNat] using h
  have ht5 := arctan_taylor_enclosure (x := (1 : ℝ) / 5) (by norm_num) (by norm_num) 13
  have ht239 := arctan_taylor_enclosure (x := (1 : ℝ) / 239) (by norm_num) (by norm_num) 13
  dsimp only at ht5 ht239
  have hr5 : (1 / 5 : ℝ) ^ (4 * 13 + 1) / (4 * (13 : ℕ) + 1 : ℝ) ≤ (1 : ℝ) / D := by
    dsimp [D]
    norm_num [Q_den]
  have hr239 : (1 / 239 : ℝ) ^ (4 * 13 + 1) / (4 * (13 : ℕ) + 1 : ℝ) ≤ (1 : ℝ) / D := by
    dsimp [D]
    norm_num [Q_den]
  have harctan5 : ScaledContains D (a5.1, a5.2 + 1) (Real.arctan (1 / 5)) := by
    constructor
    · exact ha5_sum.1.trans ht5.1
    · have hup : Real.arctan (1 / 5) ≤ (a5.2 : ℝ) / D + (1 : ℝ) / D := by
        linarith [ht5.2, ha5_sum.2, hr5]
      simpa only [Int.cast_add, Int.cast_one, add_div] using hup
  have harctan239 : ScaledContains D (a239.1, a239.2 + 1) (Real.arctan (1 / 239)) := by
    constructor
    · exact ha239_sum.1.trans ht239.1
    · have hup : Real.arctan (1 / 239) ≤ (a239.2 : ℝ) / D + (1 : ℝ) / D := by
        linarith [ht239.2, ha239_sum.2, hr239]
      simpa only [Int.cast_add, Int.cast_one, add_div] using hup
  have hpi_scaled : ScaledContains D (16 * a5.1 - 4 * (a239.2 + 1), 16 * (a5.2 + 1) - 4 * a239.1)
      Real.pi := by
    dsimp [ScaledContains] at harctan5 harctan239 ⊢
    push_cast at harctan5 harctan239 ⊢
    rw [machin_pi]
    constructor
    · rw [sub_div, mul_div_assoc, mul_div_assoc]
      linarith [harctan5.1, harctan239.2]
    · rw [sub_div, mul_div_assoc, mul_div_assoc]
      linarith [harctan5.2, harctan239.1]
  exact sDownscale_sound (by positivity) hpi_scaled

/-! ## 2. Alternating Taylor Bound for `exp (-u)` & Negative Exponential -/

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

private lemma expNegRem_bounds {m : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ expNegRem m u ∧ expNegRem m u ≤ u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hcont_rem : Continuous (fun t : ℝ => (u - t) ^ m / (m.factorial : ℝ) * Real.exp (-t)) :=
    (((continuous_const.sub continuous_id).pow m).div_const _).mul
      (Real.continuous_exp.comp continuous_neg)
  have hcont_ub : Continuous (fun t : ℝ => (u - t) ^ m / (m.factorial : ℝ)) :=
    ((continuous_const.sub continuous_id).pow m).div_const _
  constructor
  · refine intervalIntegral.integral_nonneg hu fun t ht => ?_
    have hut : 0 ≤ u - t := sub_nonneg.mpr ht.2
    positivity
  · have hmono : expNegRem m u ≤ ∫ t in (0 : ℝ)..u, (u - t) ^ m / (m.factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on hu
        (hcont_rem.intervalIntegrable 0 u) (hcont_ub.intervalIntegrable 0 u) fun t ht => ?_
      have hut : 0 ≤ u - t := sub_nonneg.mpr ht.2
      have hexp : Real.exp (-t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [ht.1])
      have hcoeff : 0 ≤ (u - t) ^ m / (m.factorial : ℝ) := by positivity
      calc (u - t) ^ m / (m.factorial : ℝ) * Real.exp (-t)
          ≤ (u - t) ^ m / (m.factorial : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp hcoeff
        _ = (u - t) ^ m / (m.factorial : ℝ) := mul_one _
    have hub_eq : ∫ t in (0 : ℝ)..u, (u - t) ^ m / (m.factorial : ℝ) =
        u ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      let F : ℝ → ℝ := fun t => -((u - t) ^ (m + 1) / ((m + 1).factorial : ℝ))
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F ((u - t) ^ m / (m.factorial : ℝ)) t := by
        intro t _
        have hsub : HasDerivAt (fun x => u - x) (-1) t := (hasDerivAt_id' t).const_sub u
        have hpow : HasDerivAt (fun x => (u - x) ^ (m + 1))
            (↑(m + 1) * (u - t) ^ (m + 1 - 1) * (-1)) t := hsub.fun_pow (m + 1)
        have hdiv := (hpow.div_const ((m + 1).factorial : ℝ)).fun_neg
        have hderiv_eq : -((↑(m + 1) * (u - t) ^ (m + 1 - 1) * (-1)) / ((m + 1).factorial : ℝ)) =
            (u - t) ^ m / (m.factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.add_sub_cancel]
          push_cast
          have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
          have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hm1, hfac]
        rw [← hderiv_eq]
        exact hdiv
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont_ub.intervalIntegrable 0 u)
      have hFu : F u = 0 := by
        dsimp [F]
        rw [sub_self, zero_pow (Nat.succ_ne_zero m), zero_div, neg_zero]
      have hF0 : F 0 = -(u ^ (m + 1) / ((m + 1).factorial : ℝ)) := by
        dsimp [F]
        rw [sub_zero]
      linarith
    exact hmono.trans_eq hub_eq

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

private lemma exp_nat_mul_eq (k : ℕ) (x : ℝ) : (Real.exp x) ^ k = Real.exp ((k : ℝ) * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

lemma exp_neg_large_le {z : ℝ} (hz : 80 ≤ z) : Real.exp (-z) ≤ (1 : ℝ) / Q_den := by
  have h1 : Real.exp (-z) ≤ Real.exp (-80) := Real.exp_le_exp.mpr (by linarith)
  have h8_3 : (8 : ℝ) / 3 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (8 / 3 : ℝ) ^ 80 ≤ Real.exp 80 := by
    have heq : Real.exp 80 = Real.exp 1 ^ 80 := by
      rw [exp_nat_mul_eq]
      norm_num
    rw [heq]
    exact pow_le_pow_left₀ (by norm_num) h8_3 80
  have hq : (Q_den : ℝ) ≤ (8 / 3 : ℝ) ^ 80 := by
    norm_num [Q_den]
  have hq_exp : (Q_den : ℝ) ≤ Real.exp 80 := hq.trans hpow
  have hinv : Real.exp (-80) ≤ (1 : ℝ) / Q_den := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 80) Q_den_pos]
    linarith
  exact h1.trans hinv

private def expHornerInterval (U : Interval) (k steps : ℕ) : Interval :=
  match steps with
  | 0 => ofInt 1
  | steps + 1 =>
    sub (ofInt 1) (divNat (mul U (expHornerInterval U (k + 1) steps)) (k + 1))

private lemma expHornerInterval_sound {U : Interval} {u : ℝ} (hu : Contains U u) :
    ∀ steps k : ℕ,
      Contains (expHornerInterval U k steps)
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
    dsimp [expHornerInterval]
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

private def sq8 (I : Interval) : Interval :=
  let I1 := mul I I
  let I2 := mul I1 I1
  let I3 := mul I2 I2
  let I4 := mul I3 I3
  let I5 := mul I4 I4
  let I6 := mul I5 I5
  let I7 := mul I6 I6
  mul I7 I7

private lemma sq8_sound {I : Interval} {y : ℝ} (hy : Contains I y) :
    Contains (sq8 I) (y ^ 256) := by
  let I1 := mul I I
  let I2 := mul I1 I1
  let I3 := mul I2 I2
  let I4 := mul I3 I3
  let I5 := mul I4 I4
  let I6 := mul I5 I5
  let I7 := mul I6 I6
  have h1 : Contains I1 (y ^ 2) := by
    rw [sq]
    exact mul_sound hy hy
  have h2 : Contains I2 (y ^ 4) := by
    rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
    exact mul_sound h1 h1
  have h3 : Contains I3 (y ^ 8) := by
    rw [show y ^ 8 = y ^ 4 * y ^ 4 by ring]
    exact mul_sound h2 h2
  have h4 : Contains I4 (y ^ 16) := by
    rw [show y ^ 16 = y ^ 8 * y ^ 8 by ring]
    exact mul_sound h3 h3
  have h5 : Contains I5 (y ^ 32) := by
    rw [show y ^ 32 = y ^ 16 * y ^ 16 by ring]
    exact mul_sound h4 h4
  have h6 : Contains I6 (y ^ 64) := by
    rw [show y ^ 64 = y ^ 32 * y ^ 32 by ring]
    exact mul_sound h5 h5
  have h7 : Contains I7 (y ^ 128) := by
    rw [show y ^ 128 = y ^ 64 * y ^ 64 by ring]
    exact mul_sound h6 h6
  rw [show y ^ 256 = y ^ 128 * y ^ 128 by ring]
  exact mul_sound h7 h7

private def expNegScaled (n : ℤ) (d : ℕ) : Interval :=
  if 80 * (d : ℤ) ≤ n then
    { lo := 0, hi := 1 }
  else
    let U : Interval :=
      { lo := floorDiv (n * Q_den) (d * 256)
        hi := ceilDiv (n * Q_den) (d * 256) }
    let loInt := expHornerInterval U 0 31
    let hiInt := expHornerInterval U 0 30
    let base : Interval := { lo := loInt.lo, hi := hiInt.hi }
    let pow := sq8 base
    { lo := max 0 pow.lo, hi := min Q_den pow.hi }

private lemma expNegScaled_sound {n : ℤ} {d : ℕ} (hn : 0 ≤ n) (hd : 0 < d) :
    Contains (expNegScaled n d) (Real.exp (-(n : ℝ) / d)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hn
  have hz_nonneg : 0 ≤ (n : ℝ) / (d : ℝ) := div_nonneg hnR hdR.le
  by_cases hlarge : 80 * (d : ℤ) ≤ n
  · simp only [expNegScaled, hlarge, ↓reduceIte]
    have h80 : (80 : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdR]
      exact_mod_cast hlarge
    have hexp_le := exp_neg_large_le h80
    rw [neg_div]
    constructor
    · dsimp only
      rw [Int.cast_zero, zero_div]
      exact (Real.exp_pos _).le
    · dsimp only
      rw [Int.cast_one]
      exact hexp_le
  · simp only [expNegScaled, hlarge, ↓reduceIte]
    let u : ℝ := (n : ℝ) / (d : ℝ) / 256
    have hu0 : 0 ≤ u := div_nonneg hz_nonneg (by norm_num)
    let U : Interval :=
      { lo := floorDiv (n * Q_den) (d * 256)
        hi := ceilDiv (n * Q_den) (d * 256) }
    have hU : Contains U u := by
      have hd256_int : (0 : ℤ) < (d : ℤ) * 256 := by positivity
      have hd256 : (0 : ℝ) < (d : ℝ) * 256 := by positivity
      constructor
      · change (floorDiv (n * Q_den) (d * 256) : ℝ) / (Q_den : ℝ) ≤ (n : ℝ) / (d : ℝ) / 256
        rw [div_div, div_le_div_iff₀ Q_den_pos hd256]
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
          floorDiv_sound (n * Q_den) (d * 256) hd256_int
      · change (n : ℝ) / (d : ℝ) / 256 ≤ (ceilDiv (n * Q_den) (d * 256) : ℝ) / (Q_den : ℝ)
        rw [div_div, div_le_div_iff₀ hd256 Q_den_pos]
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using
          ceilDiv_sound (n * Q_den) (d * 256) hd256_int
    have h32 := expHornerInterval_sound hU 31 0
    have h31 := expHornerInterval_sound hU 30 0
    have h32_eq :
        ∑ j ∈ Finset.range 32, (-u) ^ j * (Nat.factorial 0 : ℝ) / ((0 + j).factorial : ℝ) =
          expNegPartial 32 u := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    have h31_eq :
        ∑ j ∈ Finset.range 31, (-u) ^ j * (Nat.factorial 0 : ℝ) / ((0 + j).factorial : ℝ) =
          expNegPartial 31 u := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp
    rw [h32_eq] at h32
    rw [h31_eq] at h31
    have hrem31 := exp_neg_eq_partial_add_rem 31 u
    have hrem30 := exp_neg_eq_partial_add_rem 30 u
    have hlo_exp : expNegPartial 32 u ≤ Real.exp (-u) := by
      have hpos : 0 ≤ expNegRem 31 u := (expNegRem_bounds hu0).1
      have hpow : (-1 : ℝ) ^ (31 + 1) = 1 := by norm_num
      rw [show (31 + 1 : ℕ) = 32 by rfl, hpow, one_mul] at hrem31
      linarith
    have hhi_exp : Real.exp (-u) ≤ expNegPartial 31 u := by
      have hpos : 0 ≤ expNegRem 30 u := (expNegRem_bounds hu0).1
      have hpow : (-1 : ℝ) ^ (30 + 1) = -1 := by norm_num
      rw [show (30 + 1 : ℕ) = 31 by rfl, hpow] at hrem30
      linarith
    let base : Interval :=
      { lo := (expHornerInterval U 0 31).lo
        hi := (expHornerInterval U 0 30).hi }
    have hbase : Contains base (Real.exp (-u)) :=
      ⟨h32.1.trans hlo_exp, hhi_exp.trans h31.2⟩
    have hpow := sq8_sound hbase
    have hexp_pow : (Real.exp (-u)) ^ 256 = Real.exp (-(n : ℝ) / d) := by
      rw [exp_nat_mul_eq]
      congr 1
      dsimp [u]
      ring
    rw [hexp_pow] at hpow
    have hexp_nonneg : 0 ≤ Real.exp (-(n : ℝ) / d) := (Real.exp_pos _).le
    have hexp_le_one : Real.exp (-(n : ℝ) / d) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div]
      linarith
    constructor
    · by_cases hmax : 0 ≤ (sq8 base).lo
      · rw [max_eq_right hmax]
        exact hpow.1
      · rw [max_eq_left (le_of_not_ge hmax)]
        simpa only [Int.cast_zero, zero_div] using hexp_nonneg
    · by_cases hmin : (sq8 base).hi ≤ (Q_den : ℤ)
      · rw [min_eq_right hmin]
        exact hpow.2
      · rw [min_eq_left (le_of_not_ge hmin)]
        simpa only [Int.cast_natCast, div_self Q_den_ne_zero] using hexp_le_one

def expNegRatInterval (q : ℚ) : Interval :=
  expNegScaled q.num q.den

def expNegInterval (I : Interval) : Interval :=
  { lo := (expNegScaled I.hi Q_den).lo
    hi := (expNegScaled I.lo Q_den).hi }

lemma expNegRatInterval_sound {q : ℚ} (hq : 0 ≤ q) :
    Contains (expNegRatInterval q) (Real.exp (-q)) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hsound := expNegScaled_sound hnum q.den_pos
  have heq : -(q.num : ℝ) / (q.den : ℝ) = -(q : ℝ) := by
    rw [Rat.cast_def, neg_div]
  rwa [heq] at hsound

lemma expNegInterval_sound {I : Interval} {z : ℝ} (hlo : 0 ≤ I.lo) (hz : Contains I z) :
    Contains (expNegInterval I) (Real.exp (-z)) := by
  have hz0 : 0 ≤ z := contains_nonneg_of_lo_nonneg hlo hz
  have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by
    have hmul : 0 ≤ ((I.hi : ℝ) / (Q_den : ℝ)) * (Q_den : ℝ) :=
      mul_nonneg (hz0.trans hz.2) Q_den_pos.le
    rwa [div_mul_cancel₀ _ Q_den_ne_zero] at hmul
  have hhi : 0 ≤ I.hi := by
    rw [← Int.cast_zero] at hhiR
    exact Int.cast_le.mp hhiR
  have hs_hi := expNegScaled_sound hhi Q_den_pos_nat
  have hs_lo := expNegScaled_sound hlo Q_den_pos_nat
  have hle1 : Real.exp (-(I.hi : ℝ) / Q_den) ≤ Real.exp (-z) := by
    rw [Real.exp_le_exp, neg_div]
    linarith [hz.2]
  have hle2 : Real.exp (-z) ≤ Real.exp (-(I.lo : ℝ) / Q_den) := by
    rw [Real.exp_le_exp, neg_div]
    linarith [hz.1]
  exact ⟨hs_hi.1.trans hle1, hle2.trans hs_lo.2⟩

/-! ## 3. Negative Logarithm `-log (1 - h)` -/

lemma neg_log_one_sub_eq_integral {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h < 1) :
    let t := h / (2 - h);
    -Real.log (1 - h) = 2 * ∫ u in (0 : ℝ)..t, 1 / (1 - u ^ 2) := by
  intro t
  have h2mh : 0 < 2 - h := by linarith
  have ht0 : 0 ≤ t := div_nonneg hh0 h2mh.le
  have ht1 : t < 1 := (div_lt_one h2mh).mpr (by linarith)
  let F : ℝ → ℝ := fun u => Real.log (1 + u) - Real.log (1 - u)
  have hu_bounds : ∀ u ∈ Set.uIcc (0 : ℝ) t, 0 ≤ u ∧ u < 1 := by
    intro u hu
    rw [Set.uIcc_of_le ht0] at hu
    exact ⟨hu.1, hu.2.trans_lt ht1⟩
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (2 * (1 / (1 - u ^ 2))) u := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu_bounds u hu
    have h1pu : 1 + u ≠ 0 := by linarith
    have h1mu : 1 - u ≠ 0 := by linarith
    have h1mu2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + u)) u :=
      ((hasDerivAt_id' u).const_add 1).log h1pu
    have hd2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u :=
      ((hasDerivAt_id' u).const_sub 1).log h1mu
    have hderiv_eq : 1 / (1 + u) - (-1) / (1 - u) = 2 * (1 / (1 - u ^ 2)) := by
      field_simp [h1pu, h1mu, h1mu2]; ring
    rw [← hderiv_eq]
    exact hd1.fun_sub hd2
  have hcont : ContinuousOn (fun u : ℝ => 2 * (1 / (1 - u ^ 2))) (Set.uIcc 0 t) := by
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.sub (continuousOn_id.pow 2)) ?_)
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu_bounds u hu
    nlinarith
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 0 := by simp [F]
  have hFt : F t = -Real.log (1 - h) := by
    dsimp [F]
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1mh : 0 < 1 - h := by linarith
    rw [← Real.log_div h1pt.ne' h1mt.ne']
    have h1pt_mul : (1 + t) * (1 - h) = 1 - t := by
      dsimp [t]
      have h2mh_ne : 2 - h ≠ 0 := h2mh.ne'
      calc (1 + h / (2 - h)) * (1 - h)
          = ((2 - h) / (2 - h) + h / (2 - h)) * (1 - h) := by rw [div_self h2mh_ne]
        _ = ((2 - h + h) / (2 - h)) * (1 - h) := by rw [add_div]
        _ = (2 - h - h) / (2 - h) := by ring
        _ = (2 - h) / (2 - h) - h / (2 - h) := by rw [sub_div]
        _ = 1 - h / (2 - h) := by rw [div_self h2mh_ne]
    have hdiv : (1 + t) / (1 - t) = (1 - h)⁻¹ := by
      rw [div_eq_iff h1mt.ne', ← h1pt_mul, mul_left_comm, inv_mul_cancel₀ h1mh.ne', mul_one]
    rw [hdiv, Real.log_inv]
  rw [hF0, sub_zero, hFt] at hftc
  exact hftc.symm

private lemma geom_sq_sum (u : ℝ) (K : ℕ) :
    (1 - u ^ 2) * ∑ k ∈ Finset.range K, u ^ (2 * k) = 1 - u ^ (2 * K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma neg_log_one_sub_taylor_enclosure {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 4 / 5) (K : ℕ) :
    let t := h / (2 - h);
    let S := 2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1);
    S ≤ -Real.log (1 - h) ∧
      -Real.log (1 - h) ≤ S + 2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  intro t S
  have hh_lt : h < 1 := by linarith
  have heq : -Real.log (1 - h) = 2 * ∫ u in (0 : ℝ)..t, 1 / (1 - u ^ 2) :=
    neg_log_one_sub_eq_integral hh0 hh_lt
  have h2mh : 0 < 2 - h := by linarith
  have ht0 : 0 ≤ t := div_nonneg hh0 h2mh.le
  have ht1 : t < 1 := (div_lt_one h2mh).mpr (by linarith)
  have hpoly : ∀ u ∈ Set.Icc (0 : ℝ) t,
      1 / (1 - u ^ 2) = (∑ k ∈ Finset.range K, u ^ (2 * k)) + u ^ (2 * K) / (1 - u ^ 2) := by
    intro u hu
    have hu1 : u < 1 := hu.2.trans_lt ht1
    have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1]
    have hgeom := geom_sq_sum u K
    calc 1 / (1 - u ^ 2)
        = ((1 - u ^ 2) * ∑ k ∈ Finset.range K, u ^ (2 * k) + u ^ (2 * K)) / (1 - u ^ 2) := by
          rw [hgeom]
          congr 1
          ring
      _ = (∑ k ∈ Finset.range K, u ^ (2 * k)) + u ^ (2 * K) / (1 - u ^ 2) := by
          rw [add_div, mul_div_cancel_left₀ _ hden]
  let P : ℝ → ℝ := fun u => ∑ k ∈ Finset.range K, u ^ (2 * k)
  let R : ℝ → ℝ := fun u => u ^ (2 * K) / (1 - u ^ 2)
  have hP_cont : Continuous P :=
    continuous_finsetSum _ fun k _ => continuous_pow (2 * k)
  have hR_cont : ContinuousOn R (Set.uIcc 0 t) := by
    refine ContinuousOn.div (continuousOn_id.pow (2 * K))
      (continuousOn_const.sub (continuousOn_id.pow 2)) ?_
    intro u hu
    rw [Set.uIcc_of_le ht0] at hu
    have hu1 : u < 1 := hu.2.trans_lt ht1
    nlinarith [hu.1]
  have h_congr : ∫ u in (0 : ℝ)..t, 1 / (1 - u ^ 2) = ∫ u in (0 : ℝ)..t, P u + R u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le ht0] at hu
    exact hpoly u hu
  rw [h_congr, intervalIntegral.integral_add (hP_cont.intervalIntegrable 0 t)
    hR_cont.intervalIntegrable] at heq
  have hP_int : 2 * ∫ u in (0 : ℝ)..t, P u = S := by
    dsimp [P, S]
    rw [intervalIntegral.integral_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      push_cast
      ring
    · intro k _
      exact (continuous_pow (2 * k)).intervalIntegrable 0 t
  have hR_nonneg : 0 ≤ ∫ u in (0 : ℝ)..t, R u := by
    refine intervalIntegral.integral_nonneg ht0 fun u hu => ?_
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u < 1 := hu.2.trans_lt ht1
    have hden : 0 < 1 - u ^ 2 := by nlinarith
    dsimp [R]
    positivity
  have hR_ub : ∫ u in (0 : ℝ)..t, R u ≤
      t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
    have hmono : ∫ u in (0 : ℝ)..t, R u ≤ ∫ u in (0 : ℝ)..t, u ^ (2 * K) / (1 - t ^ 2) := by
      refine intervalIntegral.integral_mono_on ht0 hR_cont.intervalIntegrable
        (((continuous_pow (2 * K)).div_const _).intervalIntegrable 0 t) fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1
      have hu1 : u < 1 := hu.2.trans_lt ht1
      have hden_u : 0 < 1 - u ^ 2 := by nlinarith
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith
      have hden_le : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      dsimp [R]
      rw [div_le_div_iff₀ hden_u hden_t]
      exact mul_le_mul_of_nonneg_left hden_le (by positivity)
    have hint_ub : ∫ u in (0 : ℝ)..t, u ^ (2 * K) / (1 - t ^ 2) =
        t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hden_ne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      have hden_t : 1 - t ^ 2 ≠ 0 := by nlinarith
      push_cast
      field_simp [hden_ne, hden_t]
    exact hmono.trans_eq hint_ub
  rw [mul_add, hP_int] at heq
  constructor
  · linarith
  · have h2R : 2 * ∫ u in (0 : ℝ)..t, R u ≤
        2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hR_ub (by norm_num)
    linarith

private def logHornerInterval (U : Interval) (k steps : ℕ) : Interval :=
  match steps with
  | 0 => { lo := 0, hi := 0 }
  | steps + 1 =>
    add (divNat (ofInt 1) (2 * k + 1)) (mul U (logHornerInterval U (k + 1) steps))

private lemma logHornerInterval_sound {U : Interval} {u : ℝ} (hu : Contains U u) :
    ∀ steps k : ℕ,
      Contains (logHornerInterval U k steps)
        (∑ j ∈ Finset.range steps, u ^ j / (2 * ((k + j : ℕ) : ℝ) + 1)) := by
  intro steps
  induction steps with
  | zero =>
    intro k
    simp [logHornerInterval, Contains]
  | succ steps ih =>
    intro k
    dsimp [logHornerInterval]
    have h1 := divNat_sound (Nat.succ_pos (2 * k)) (ofInt_sound 1)
    have h2 := mul_sound hu (ih (k + 1))
    have hadd := add_sound h1 h2
    have heq : ((1 : ℤ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) +
        u * ∑ j ∈ Finset.range steps, u ^ j / (2 * ((k + 1 + j : ℕ) : ℝ) + 1) =
        ∑ j ∈ Finset.range (steps + 1), u ^ j / (2 * ((k + j : ℕ) : ℝ) + 1) := by
      conv_rhs => rw [Finset.sum_range_succ', add_comm]
      congr 1
      · push_cast
        ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + (j + 1) = k + 1 + j by omega, pow_succ]
        ring
    rw [← heq]
    exact hadd

private def negLogOneSubScaled (n : ℤ) (d : ℕ) : Interval :=
  if 0 ≤ n ∧ 5 * n ≤ 4 * (d : ℤ) ∧ 0 < d then
    let den : ℤ := 2 * (d : ℤ) - n
    let T : Interval := { lo := floorDiv (n * Q_den) den, hi := ceilDiv (n * Q_den) den }
    let U : Interval := mul T T
    let twoT : Interval := add T T
    let halfSum := logHornerInterval U 0 100
    let S_int := mul twoT halfSum
    { lo := max 0 S_int.lo, hi := S_int.hi + 1 }
  else
    { lo := 0, hi := 0 }

private lemma negLogOneSubScaled_sound {n : ℤ} {d : ℕ}
    (hn : 0 ≤ n) (h5n : 5 * n ≤ 4 * (d : ℤ)) (hd : 0 < d) :
    Contains (negLogOneSubScaled n d) (-Real.log (1 - (n : ℝ) / d)) := by
  have hcond : 0 ≤ n ∧ 5 * n ≤ 4 * (d : ℤ) ∧ 0 < d := ⟨hn, h5n, hd⟩
  simp only [negLogOneSubScaled, hcond, and_self, ↓reduceIte]
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnR : (0 : ℝ) ≤ (n : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hn
  let h : ℝ := (n : ℝ) / (d : ℝ)
  have hh0 : 0 ≤ h := div_nonneg hnR hdR.le
  have hh1 : h ≤ 4 / 5 := by
    dsimp [h]
    rw [div_le_iff₀ hdR]
    have h5nR : 5 * (n : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast h5n
    linarith
  have h2mh : 0 < 2 - h := by linarith
  let t : ℝ := h / (2 - h)
  have ht0 : 0 ≤ t := div_nonneg hh0 h2mh.le
  have ht_le : t ≤ 2 / 3 := by
    dsimp [t]
    rw [div_le_div_iff₀ h2mh (by norm_num)]
    linarith
  let den : ℤ := 2 * (d : ℤ) - n
  have hden_pos : 0 < den := by
    dsimp [den]
    omega
  have hden_posR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden_pos
  have ht_eq : (n : ℝ) / (den : ℝ) = t := by
    dsimp [t, h, den]
    have hden_eq : ((2 * (d : ℤ) - n : ℤ) : ℝ) = 2 * (d : ℝ) - (n : ℝ) := by
      push_cast
      ring
    have h2dn : 2 * (d : ℝ) - (n : ℝ) ≠ 0 := by linarith
    rw [hden_eq]
    field_simp [hdR.ne', h2mh.ne', h2dn]
  let T : Interval := { lo := floorDiv (n * Q_den) den, hi := ceilDiv (n * Q_den) den }
  have hT : Contains T t := by
    rw [← ht_eq]
    constructor
    · change (floorDiv (n * Q_den) den : ℝ) / (Q_den : ℝ) ≤ (n : ℝ) / (den : ℝ)
      rw [div_le_div_iff₀ Q_den_pos hden_posR]
      simpa only [Int.cast_mul, Int.cast_natCast] using floorDiv_sound (n * Q_den) den hden_pos
    · change (n : ℝ) / (den : ℝ) ≤ (ceilDiv (n * Q_den) den : ℝ) / (Q_den : ℝ)
      rw [div_le_div_iff₀ hden_posR Q_den_pos]
      simpa only [Int.cast_mul, Int.cast_natCast] using ceilDiv_sound (n * Q_den) den hden_pos
  have hU := mul_sound hT hT
  have htwoT := add_sound hT hT
  have hhalf := logHornerInterval_sound hU 100 0
  have hS_int := mul_sound htwoT hhalf
  have hS_eq : (t + t) * ∑ j ∈ Finset.range 100,
      (t * t) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1) =
      2 * ∑ k ∈ Finset.range 100, t ^ (2 * k + 1) / (2 * k + 1) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range 100,
          (t + t) * ((t * t) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1))
        = ∑ j ∈ Finset.range 100, 2 * (t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [zero_add, ← sq, ← pow_mul, pow_succ']
          ring
      _ = 2 * ∑ k ∈ Finset.range 100, t ^ (2 * k + 1) / (2 * k + 1) := by
          rw [← Finset.mul_sum]
  rw [hS_eq] at hS_int
  have htaylor := neg_log_one_sub_taylor_enclosure hh0 hh1 100
  dsimp only at htaylor
  have hrem_le : 2 * t ^ (2 * 100 + 1) / ((2 * (100 : ℕ) + 1 : ℝ) * (1 - t ^ 2)) ≤ (1 : ℝ) / Q_den := by
    have hpow_le : t ^ (2 * 100 + 1) ≤ (2 / 3 : ℝ) ^ 201 :=
      pow_le_pow_left₀ ht0 ht_le 201
    have hden_ge : (5 : ℝ) / 9 ≤ 1 - t ^ 2 := by
      have hsq : t ^ 2 ≤ (2 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht_le 2
      linarith
    have h201 : (2 * (100 : ℕ) + 1 : ℝ) = 201 := by norm_num
    have h1 : 2 * t ^ (2 * 100 + 1) / ((2 * (100 : ℕ) + 1 : ℝ) * (1 - t ^ 2)) ≤
        2 * (2 / 3 : ℝ) ^ 201 / (201 * (5 / 9)) := by
      rw [h201]
      have hden_pos_l : 0 < (201 : ℝ) * (1 - t ^ 2) := by
        have h1t : 0 < 1 - t ^ 2 := by linarith
        positivity
      rw [div_le_div_iff₀ hden_pos_l (by norm_num)]
      have hden_le : (201 : ℝ) * (5 / 9) ≤ (201 : ℝ) * (1 - t ^ 2) :=
        mul_le_mul_of_nonneg_left hden_ge (by norm_num)
      have hnum_le : 2 * t ^ (2 * 100 + 1) ≤ 2 * (2 / 3 : ℝ) ^ 201 := by linarith
      exact mul_le_mul hnum_le hden_le (by norm_num) (by norm_num)
    have h2 : 2 * (2 / 3 : ℝ) ^ 201 / (201 * (5 / 9)) ≤ (1 : ℝ) / Q_den := by
      have h8 : (2 / 3 : ℝ) ^ 8 ≤ 1 / 25 := by norm_num
      have h200 : (2 / 3 : ℝ) ^ 200 ≤ (1 / 25 : ℝ) ^ 25 := by
        calc (2 / 3 : ℝ) ^ 200
            = ((2 / 3 : ℝ) ^ 8) ^ 25 := by ring
          _ ≤ (1 / 25 : ℝ) ^ 25 := pow_le_pow_left₀ (by positivity) h8 25
      have h201_le : (2 / 3 : ℝ) ^ 201 ≤ (2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25 := by
        calc (2 / 3 : ℝ) ^ 201
            = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ 200 := by ring
          _ ≤ (2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25 := by linarith
      have hnum : 2 * (2 / 3 : ℝ) ^ 201 / (201 * (5 / 9)) ≤
          2 * ((2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25) / (201 * (5 / 9)) := by
        linarith
      have hq : 2 * ((2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25) / (201 * (5 / 9)) ≤ (1 : ℝ) / Q_den := by
        norm_num [Q_den]
      exact hnum.trans hq
    exact h1.trans h2
  have hlog_nonneg : 0 ≤ -Real.log (1 - h) := by
    have h1mh_pos : 0 < 1 - h := by linarith
    have h1mh_le : 1 - h ≤ 1 := by linarith
    linarith [Real.log_nonpos h1mh_pos.le h1mh_le]
  let S_int := mul (add T T) (logHornerInterval (mul T T) 0 100)
  constructor
  · by_cases hmax : 0 ≤ S_int.lo
    · rw [max_eq_right hmax]
      exact hS_int.1.trans htaylor.1
    · rw [max_eq_left (le_of_not_ge hmax)]
      simpa only [Int.cast_zero, zero_div] using hlog_nonneg
  · have hup : -Real.log (1 - h) ≤ (S_int.hi : ℝ) / Q_den + 1 / Q_den := by
      linarith [htaylor.2, hS_int.2, hrem_le]
    simpa only [Int.cast_add, Int.cast_one, add_div] using hup

def negLogOneSubRatInterval (q : ℚ) : Interval :=
  negLogOneSubScaled q.num q.den

lemma negLogOneSubRatInterval_sound {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 4 / 5) :
    Contains (negLogOneSubRatInterval q) (-Real.log (1 - q)) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  have h5num : 5 * q.num ≤ 4 * (q.den : ℤ) := by
    have hq_le : (q : ℝ) ≤ 4 / 5 := (Rat.cast_le.mpr hq1).trans_eq (by norm_num)
    rw [Rat.cast_def, div_le_iff₀ (Nat.cast_pos.mpr q.den_pos)] at hq_le
    have h5 : 5 * (q.num : ℝ) ≤ 4 * (q.den : ℝ) := by linarith
    exact_mod_cast h5
  have hsound := negLogOneSubScaled_sound hnum h5num q.den_pos
  rwa [← Rat.cast_def] at hsound

def negLogOneSubInterval (I : Interval) : Interval :=
  { lo := (negLogOneSubScaled I.lo Q_den).lo
    hi := (negLogOneSubScaled I.hi Q_den).hi }

lemma negLogOneSubInterval_sound {I : Interval} {h : ℝ}
    (hlo : 0 ≤ I.lo) (hhi : I.hi ≤ 4 * Q_den / 5) (hh : Contains I h) :
    Contains (negLogOneSubInterval I) (-Real.log (1 - h)) := by
  have h5hi : 5 * I.hi ≤ 4 * (Q_den : ℤ) := by
    have hqn : 4 * Q_den / 5 = 8 * 10 ^ 31 := by norm_num [Q_den]
    have hqi : (4 * (Q_den : ℤ) / 5 : ℤ) = 8 * 10 ^ 31 := by norm_num [Q_den]
    have hhi' : I.hi ≤ 8 * 10 ^ 31 := by simpa [hqn, hqi] using hhi
    have hQ : (Q_den : ℤ) = 10 ^ 32 := by norm_num [Q_den]
    linarith
  have hlo_le_hi : I.lo ≤ I.hi := by
    have h1 : (I.lo : ℝ) / Q_den ≤ (I.hi : ℝ) / Q_den := hh.1.trans hh.2
    rw [div_le_div_iff₀ Q_den_pos Q_den_pos] at h1
    have h2 : (I.lo : ℝ) ≤ (I.hi : ℝ) := le_of_mul_le_mul_right h1 Q_den_pos
    exact Int.cast_le.mp h2
  have hhi_nonneg : 0 ≤ I.hi := hlo.trans hlo_le_hi
  have h5lo : 5 * I.lo ≤ 4 * (Q_den : ℤ) := by linarith
  have hs_lo := negLogOneSubScaled_sound hlo h5lo Q_den_pos_nat
  have hs_hi := negLogOneSubScaled_sound hhi_nonneg h5hi Q_den_pos_nat
  have hhi_lt1 : (I.hi : ℝ) / Q_den < 1 := by
    have h5hiR : 5 * (I.hi : ℝ) ≤ 4 * (Q_den : ℝ) := by exact_mod_cast h5hi
    rw [div_lt_one Q_den_pos]
    linarith [Q_den_pos]
  have h1m_hi_pos : 0 < 1 - (I.hi : ℝ) / Q_den := by linarith
  have h1m_h_pos : 0 < 1 - h := by linarith [hh.2]
  have hlog_le1 : -Real.log (1 - (I.lo : ℝ) / Q_den) ≤ -Real.log (1 - h) := by
    have h1 : 1 - h ≤ 1 - (I.lo : ℝ) / Q_den := by linarith [hh.1]
    linarith [Real.log_le_log h1m_h_pos h1]
  have hlog_le2 : -Real.log (1 - h) ≤ -Real.log (1 - (I.hi : ℝ) / Q_den) := by
    have h2 : 1 - (I.hi : ℝ) / Q_den ≤ 1 - h := by linarith [hh.2]
    linarith [Real.log_le_log h1m_hi_pos h2]
  exact ⟨hs_lo.1.trans hlog_le1, hlog_le2.trans hs_hi.2⟩

/-! ## 4. Gaussian Integral & `g(t) = (t - 1) * exp (-t / 2)` Enclosures -/

lemma gaussian_integral_0_to_r_enclosure {r : ℝ} (hr0 : 0 ≤ r) (hr8 : r ≤ 8) :
    let S := ∑ k ∈ Finset.range 161,
      (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 ^ k * Nat.factorial k : ℝ) * (2 * k + 1));
    |(∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2)) - S| ≤ (1 : ℝ) / Q_den := by
  intro S
  let P : ℝ → ℝ := fun t =>
    ∑ k ∈ Finset.range 161, (-1 : ℝ) ^ k * t ^ (2 * k) / (2 ^ k * (k.factorial : ℝ))
  have hP_eq : ∀ t : ℝ, P t = expNegPartial 161 (t ^ 2 / 2) := by
    intro t
    dsimp [P, expNegPartial]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_eq_neg_one_mul (t ^ 2 / 2), mul_pow, div_pow, ← pow_mul]
    ring
  have hdiff_eq : ∀ t : ℝ, P t - Real.exp (-t ^ 2 / 2) = expNegRem 160 (t ^ 2 / 2) := by
    intro t
    have hrem := exp_neg_eq_partial_add_rem 160 (t ^ 2 / 2)
    have hpow : (-1 : ℝ) ^ (160 + 1) = -1 := by norm_num
    have hexp_arg : -(t ^ 2 / 2) = -t ^ 2 / 2 := by ring
    rw [hpow, hexp_arg, ← hP_eq t] at hrem
    linarith
  have h_exp_cont : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2)) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have h_P_cont : Continuous P :=
    continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (continuous_pow (2 * k))).div_const _
  have hP_int : ∫ t in (0 : ℝ)..r, P t = S := by
    dsimp [P, S]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow,
        zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
      have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hfac, h2k, h2k1]
    · intro k _
      exact ((continuous_const.mul (continuous_pow (2 * k))).div_const _).intervalIntegrable 0 r
  have hsub_int : S - ∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2) =
      ∫ t in (0 : ℝ)..r, P t - Real.exp (-t ^ 2 / 2) := by
    rw [← hP_int, intervalIntegral.integral_sub (h_P_cont.intervalIntegrable 0 r)
      (h_exp_cont.intervalIntegrable 0 r)]
  have hnonneg : 0 ≤ S - ∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2) := by
    rw [hsub_int]
    refine intervalIntegral.integral_nonneg hr0 fun t _ => ?_
    rw [hdiff_eq t]
    exact (expNegRem_bounds (by positivity)).1
  have habs : |(∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2)) - S| =
      S - ∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2) := by
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
  rw [habs, hsub_int]
  have hmono : ∫ t in (0 : ℝ)..r, P t - Real.exp (-t ^ 2 / 2) ≤
      ∫ t in (0 : ℝ)..r, t ^ 322 / (2 ^ 161 * (Nat.factorial 161 : ℝ)) := by
    refine intervalIntegral.integral_mono_on hr0
      ((h_P_cont.sub h_exp_cont).intervalIntegrable 0 r)
      (((continuous_pow 322).div_const _).intervalIntegrable 0 r) fun t _ => ?_
    rw [hdiff_eq t]
    have hub := (expNegRem_bounds (m := 160) (by positivity : 0 ≤ t ^ 2 / 2)).2
    convert hub using 1
    rw [div_pow, ← pow_mul]
    ring
  have hub_int : ∫ t in (0 : ℝ)..r, t ^ 322 / (2 ^ 161 * (Nat.factorial 161 : ℝ)) =
      r ^ 323 / ((2 ^ 161 * (Nat.factorial 161 : ℝ)) * 323) := by
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hr_pow : r ^ 323 ≤ (8 : ℝ) ^ 323 := pow_le_pow_left₀ hr0 hr8 323
  have hnum_le : r ^ 323 / ((2 ^ 161 * (Nat.factorial 161 : ℝ)) * 323) ≤
      (8 : ℝ) ^ 323 / ((2 ^ 161 * (Nat.factorial 161 : ℝ)) * 323) :=
    div_le_div_of_nonneg_right hr_pow (by positivity)
  have h8pow : 8 ^ 323 = 16777216 ^ 40 * 512 := by
    rw [show (16777216 : ℕ) = 8 ^ 8 by norm_num, show (512 : ℕ) = 8 ^ 3 by norm_num,
      ← pow_mul, ← pow_add]
  have hfac : 8 ^ 323 * Q_den ≤ 2 ^ 161 * Nat.factorial 161 * 323 := by
    rw [h8pow]
    norm_num [Q_den]
  have hbound : (8 : ℝ) ^ 323 / ((2 ^ 161 * (Nat.factorial 161 : ℝ)) * 323) ≤ (1 : ℝ) / Q_den := by
    rw [div_le_div_iff₀ (by positivity) Q_den_pos, one_mul]
    exact_mod_cast hfac
  exact hmono.trans (hub_int.le.trans (hnum_le.trans hbound))

private def gaussSeriesAux (U : ℤ × ℤ) (k steps : ℕ) (term acc : ℤ × ℤ) : ℤ × ℤ :=
  match steps with
  | 0 => acc
  | steps + 1 =>
    let S_den : ℕ := Q_den * Q_den
    let acc' := sAdd acc (sDivNat term (2 * k + 1))
    let term' := sNeg (sDivNat (sMul S_den term U) (k + 1))
    gaussSeriesAux U (k + 1) steps term' acc'

private lemma gaussSeriesAux_sound {U : ℤ × ℤ} {r u : ℝ} (hu_eq : u = r ^ 2 / 2)
    (hU : ScaledContains (Q_den * Q_den) U u) :
    ∀ steps k : ℕ, ∀ term acc : ℤ × ℤ, ∀ a_val : ℝ,
      ScaledContains (Q_den * Q_den) term ((-1 : ℝ) ^ k * r ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ))) →
      ScaledContains (Q_den * Q_den) acc a_val →
      ScaledContains (Q_den * Q_den) (gaussSeriesAux U k steps term acc)
        (a_val + ∑ j ∈ Finset.range steps,
          (-1 : ℝ) ^ (k + j) * r ^ (2 * (k + j) + 1) /
            ((2 ^ (k + j) * Nat.factorial (k + j) : ℝ) * (2 * ((k + j : ℕ) : ℝ) + 1))) := by
  intro steps
  induction steps with
  | zero =>
    intro k term acc a_val _ hacc
    simpa [gaussSeriesAux] using hacc
  | succ steps ih =>
    intro k term acc a_val hterm hacc
    dsimp [gaussSeriesAux]
    have hS_pos : 0 < Q_den * Q_den := Nat.mul_pos Q_den_pos_nat Q_den_pos_nat
    set t_val := (-1 : ℝ) ^ k * r ^ (2 * k + 1) / (2 ^ k * (k.factorial : ℝ))
    have hacc' : ScaledContains (Q_den * Q_den) (sAdd acc (sDivNat term (2 * k + 1)))
        (a_val + t_val / ((2 * k + 1 : ℕ) : ℝ)) :=
      sAdd_sound hacc (sDivNat_sound hS_pos (Nat.succ_pos (2 * k)) hterm)
    have hterm' : ScaledContains (Q_den * Q_den)
        (sNeg (sDivNat (sMul (Q_den * Q_den) term U) (k + 1)))
        ((-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1) + 1) /
          (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) := by
      have hmul := sMul_sound hS_pos hterm hU
      have hdiv := sDivNat_sound hS_pos (Nat.succ_pos k) hmul
      have hneg := sNeg_sound hdiv
      have heq : -(t_val * u / ((k + 1 : ℕ) : ℝ)) =
          (-1 : ℝ) ^ (k + 1) * r ^ (2 * (k + 1) + 1) /
            (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) := by
        rw [hu_eq, pow_succ (-1 : ℝ), pow_succ (2 : ℝ), Nat.factorial_succ]
        have hpow : r ^ (2 * (k + 1) + 1) = r ^ (2 * k + 1) * r ^ 2 := by
          rw [← pow_add, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
        rw [hpow]
        have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        dsimp [t_val]
        push_cast
        field_simp [hfac, hk1]
      rw [← heq]
      exact hneg
    have hrec := ih (k + 1) _ _ (a_val + t_val / ((2 * k + 1 : ℕ) : ℝ)) hterm' hacc'
    have hrhs : a_val + t_val / ((2 * k + 1 : ℕ) : ℝ) +
        ∑ j ∈ Finset.range steps,
          (-1 : ℝ) ^ (k + 1 + j) * r ^ (2 * (k + 1 + j) + 1) /
            ((2 ^ (k + 1 + j) * Nat.factorial (k + 1 + j) : ℝ) *
              (2 * ((k + 1 + j : ℕ) : ℝ) + 1)) =
        a_val + ∑ j ∈ Finset.range (steps + 1),
          (-1 : ℝ) ^ (k + j) * r ^ (2 * (k + j) + 1) /
            ((2 ^ (k + j) * Nat.factorial (k + j) : ℝ) *
              (2 * ((k + j : ℕ) : ℝ) + 1)) := by
      conv_rhs => rhs; rw [Finset.sum_range_succ', add_comm]
      rw [← add_assoc]
      congr 1
      · congr 1
        dsimp [t_val]
        push_cast
        rw [div_div]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show k + (j + 1) = k + 1 + j by omega]
    rw [← hrhs]
    exact hrec

private def gaussR0 (n : ℤ) : ℤ × ℤ :=
  (n * (Q_den : ℤ), n * (Q_den : ℤ))

private def gaussU (n : ℤ) : ℤ × ℤ :=
  sDivNat (sMul (Q_den * Q_den) (gaussR0 n) (gaussR0 n)) 2

private def gaussSeriesVal (n : ℤ) : ℤ × ℤ :=
  gaussSeriesAux (gaussU n) 0 161 (gaussR0 n) (0, 0)

private lemma gaussSeriesVal_sound (n : ℤ) :
    let r : ℝ := (n : ℝ) / Q_den;
    ScaledContains (Q_den * Q_den) (gaussSeriesVal n)
      (∑ k ∈ Finset.range 161,
        (-1 : ℝ) ^ k * r ^ (2 * k + 1) / ((2 ^ k * Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1))) := by
  intro r
  have hS_pos : 0 < Q_den * Q_den := Nat.mul_pos Q_den_pos_nat Q_den_pos_nat
  have hR0 : ScaledContains (Q_den * Q_den) (gaussR0 n) r := by
    have heq : ((n * (Q_den : ℤ) : ℤ) : ℝ) / ((Q_den * Q_den : ℕ) : ℝ) = r := by
      dsimp [r]
      push_cast
      field_simp [Q_den_ne_zero]
    exact ⟨le_of_eq heq, le_of_eq heq.symm⟩
  have hU : ScaledContains (Q_den * Q_den) (gaussU n) (r ^ 2 / 2) := by
    dsimp [gaussU]
    rw [show r ^ 2 / 2 = (r * r) / ((2 : ℕ) : ℝ) by rw [Nat.cast_ofNat]; ring]
    exact sDivNat_sound hS_pos (by norm_num) (sMul_sound hS_pos hR0 hR0)
  have hterm0 : ScaledContains (Q_den * Q_den) (gaussR0 n)
      ((-1 : ℝ) ^ 0 * r ^ (2 * 0 + 1) / (2 ^ 0 * (Nat.factorial 0 : ℝ))) := by
    simpa only [pow_zero, one_mul, mul_zero, zero_add, pow_one, Nat.factorial_zero,
      Nat.cast_one, div_one] using hR0
  have hacc0 : ScaledContains (Q_den * Q_den) (0, 0) 0 := by
    simp [ScaledContains]
  have hS := gaussSeriesAux_sound rfl hU 161 0 (gaussR0 n) (0, 0) 0 hterm0 hacc0
  dsimp only [gaussSeriesVal]
  simpa only [zero_add] using hS

private def gaussPoint (n : ℤ) : Interval :=
  let S_scaled := gaussSeriesVal n
  let res := sDownscale Q_den (S_scaled.1 - (Q_den : ℤ), S_scaled.2 + (Q_den : ℤ))
  { lo := max 0 res.lo, hi := res.hi }

private lemma gaussPoint_from_series {n : ℤ} (hn0 : 0 ≤ n) (hn8 : n ≤ 8 * (Q_den : ℤ))
    (S_scaled : ℤ × ℤ)
    (hS_scaled : ScaledContains (Q_den * Q_den) S_scaled
      (∑ k ∈ Finset.range 161,
        (-1 : ℝ) ^ k * ((n : ℝ) / Q_den) ^ (2 * k + 1) /
          ((2 ^ k * Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1)))) :
    let res := sDownscale Q_den (S_scaled.1 - (Q_den : ℤ), S_scaled.2 + (Q_den : ℤ));
    Contains { lo := max 0 res.lo, hi := res.hi }
      (∫ t in (0 : ℝ)..((n : ℝ) / Q_den), Real.exp (-t ^ 2 / 2)) := by
  intro res
  let r : ℝ := (n : ℝ) / (Q_den : ℝ)
  have hn0R : (0 : ℝ) ≤ (n : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hn0
  have hr0 : 0 ≤ r := div_nonneg hn0R Q_den_pos.le
  have hr8 : r ≤ 8 := by
    dsimp [r]
    rw [div_le_iff₀ Q_den_pos]
    exact_mod_cast hn8
  have h_encl := gaussian_integral_0_to_r_enclosure hr0 hr8
  dsimp only at h_encl
  obtain ⟨hlow, hhigh⟩ := abs_le.mp h_encl
  have hwid : ((Q_den : ℤ) : ℝ) / ((Q_den * Q_den : ℕ) : ℝ) = (1 : ℝ) / Q_den := by
    push_cast
    field_simp [Q_den_ne_zero]
  have hencl : ScaledContains (Q_den * Q_den) (S_scaled.1 - (Q_den : ℤ), S_scaled.2 + (Q_den : ℤ))
      (∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2)) := by
    dsimp [ScaledContains] at hS_scaled ⊢
    constructor
    · rw [Int.cast_sub, sub_div, hwid]
      linarith [hS_scaled.1, hlow]
    · rw [Int.cast_add, add_div, hwid]
      linarith [hS_scaled.2, hhigh]
  have hres : Contains res (∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2)) :=
    sDownscale_sound Q_den_pos_nat hencl
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hr0 fun t _ => (Real.exp_pos _).le
  constructor
  · by_cases hmax : 0 ≤ res.lo
    · rw [max_eq_right hmax]
      exact hres.1
    · rw [max_eq_left (le_of_not_ge hmax)]
      simpa only [Int.cast_zero, zero_div] using hint_nonneg
  · exact hres.2

private lemma gaussPoint_sound {n : ℤ} (hn0 : 0 ≤ n) (hn8 : n ≤ 8 * (Q_den : ℤ)) :
    Contains (gaussPoint n) (∫ t in (0 : ℝ)..((n : ℝ) / Q_den), Real.exp (-t ^ 2 / 2)) :=
  gaussPoint_from_series hn0 hn8 (gaussSeriesVal n) (gaussSeriesVal_sound n)

private lemma gauss_integral_mono {a b : ℝ} (hab : a ≤ b) :
    ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2 / 2) ≤ ∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2 / 2) := by
  have hc : Continuous (fun t : ℝ => Real.exp (-t ^ 2 / 2)) :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have hsplit : (∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2 / 2)) +
      (∫ t in a..b, Real.exp (-t ^ 2 / 2)) =
      ∫ t in (0 : ℝ)..b, Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b)
  have hnonneg : 0 ≤ ∫ t in a..b, Real.exp (-t ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hab fun t _ => (Real.exp_pos _).le
  linarith

def gaussIntInterval (R : Interval) : Interval :=
  { lo := (gaussPoint R.lo).lo
    hi := (gaussPoint R.hi).hi }

lemma gaussIntInterval_sound {R : Interval} {r : ℝ}
    (hlo : 0 ≤ R.lo) (hhi : R.hi ≤ 8 * Q_den) (hr : Contains R r) :
    Contains (gaussIntInterval R) (∫ t in (0 : ℝ)..r, Real.exp (-t ^ 2 / 2)) := by
  have hhiZ : R.hi ≤ 8 * (Q_den : ℤ) := by
    have hQ : (Q_den : ℤ) = 10 ^ 32 := by norm_num [Q_den]
    have hQn : 8 * Q_den = 8 * 10 ^ 32 := by norm_num [Q_den]
    simpa [hQ, hQn] using hhi
  have hlo_le_hi : R.lo ≤ R.hi := by
    have h1 : (R.lo : ℝ) / Q_den ≤ (R.hi : ℝ) / Q_den := hr.1.trans hr.2
    rw [div_le_div_iff₀ Q_den_pos Q_den_pos] at h1
    exact Int.cast_le.mp (le_of_mul_le_mul_right h1 Q_den_pos)
  have hlo8 : R.lo ≤ 8 * (Q_den : ℤ) := hlo_le_hi.trans hhiZ
  have hhi0 : 0 ≤ R.hi := hlo.trans hlo_le_hi
  have hp_lo := gaussPoint_sound hlo hlo8
  have hp_hi := gaussPoint_sound hhi0 hhiZ
  exact ⟨hp_lo.1.trans (gauss_integral_mono hr.1), (gauss_integral_mono hr.2).trans hp_hi.2⟩

def gInterval (T : Interval) : Interval :=
  let tMinus1 := sub T (ofInt 1)
  let halfT : Interval := { lo := floorDiv T.lo 2, hi := ceilDiv T.hi 2 }
  mul tMinus1 (expNegInterval halfT)

lemma gInterval_sound {T : Interval} {t : ℝ} (hlo : 0 ≤ T.lo) (ht : Contains T t) :
    Contains (gInterval T) ((t - 1) * Real.exp (-t / 2)) := by
  let tMinus1 := sub T (ofInt 1)
  let halfT : Interval := { lo := floorDiv T.lo 2, hi := ceilDiv T.hi 2 }
  have ht1 : Contains tMinus1 (t - 1) := by
    simpa only [Int.cast_one] using sub_sound ht (ofInt_sound 1)
  have hhalf_lo : 0 ≤ halfT.lo := Int.ediv_nonneg hlo (by norm_num)
  have hhalf : Contains halfT (t / 2) := by
    constructor
    · change (floorDiv T.lo 2 : ℝ) / (Q_den : ℝ) ≤ t / 2
      have hfl : (floorDiv T.lo 2 : ℝ) * 2 ≤ (T.lo : ℝ) := by
        simpa only [Int.cast_ofNat] using floorDiv_sound T.lo 2 (by norm_num)
      have h1 : (floorDiv T.lo 2 : ℝ) / (Q_den : ℝ) ≤ ((T.lo : ℝ) / (Q_den : ℝ)) / 2 := by
        rw [div_div, div_le_div_iff₀ Q_den_pos (mul_pos Q_den_pos two_pos)]
        calc (floorDiv T.lo 2 : ℝ) * ((Q_den : ℝ) * 2)
            = ((floorDiv T.lo 2 : ℝ) * 2) * (Q_den : ℝ) := by ring
          _ ≤ (T.lo : ℝ) * (Q_den : ℝ) := mul_le_mul_of_nonneg_right hfl Q_den_pos.le
      exact h1.trans (div_le_div_of_nonneg_right ht.1 (by norm_num))
    · change t / 2 ≤ (ceilDiv T.hi 2 : ℝ) / (Q_den : ℝ)
      have hce : (T.hi : ℝ) ≤ (ceilDiv T.hi 2 : ℝ) * 2 := by
        simpa only [Int.cast_ofNat] using ceilDiv_sound T.hi 2 (by norm_num)
      have h2 : ((T.hi : ℝ) / (Q_den : ℝ)) / 2 ≤ (ceilDiv T.hi 2 : ℝ) / (Q_den : ℝ) := by
        rw [div_div, div_le_div_iff₀ (mul_pos Q_den_pos two_pos) Q_den_pos]
        calc (T.hi : ℝ) * (Q_den : ℝ)
            ≤ ((ceilDiv T.hi 2 : ℝ) * 2) * (Q_den : ℝ) := mul_le_mul_of_nonneg_right hce Q_den_pos.le
          _ = (ceilDiv T.hi 2 : ℝ) * ((Q_den : ℝ) * 2) := by ring
      exact (div_le_div_of_nonneg_right ht.2 (by norm_num)).trans h2
  have hexp : Contains (expNegInterval halfT) (Real.exp (-t / 2)) := by
    simpa only [neg_div] using expNegInterval_sound hhalf_lo hhalf
  exact mul_sound ht1 hexp

end KomlosConjecture.Numeric.IntervalTranscendentals

import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Numeric.Cert.FastLog

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals

/-!
# Fast Adaptive-Degree Interval Evaluation of `-log (1 - q / 10000000)`

This module implements an adaptive-degree Horner evaluator `negLogOneSubFast` for
`-Real.log (1 - (q : ℝ) / qLogScale)` with `5 * q ≤ 4 * qLogScale`, together with a
list-based accumulator `LValRowInterval` for row linear combinations.
-/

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

def qLogScale : ℕ := 10000000

def chooseLogK (q : ℕ) : ℕ :=
  if q = 0 then 0
  else if q ≤ 100 then 4
  else if q ≤ 10000 then 6
  else if q ≤ 100000 then 8
  else if q ≤ 500000 then 11
  else if q ≤ 2000000 then 18
  else if q ≤ 4000000 then 28
  else if q ≤ 6000000 then 44
  else 100

def logHorner (U : Interval) (k steps : ℕ) : Interval :=
  match steps with
  | 0 => { lo := 0, hi := 0 }
  | steps + 1 => add (divNat (ofInt 1) (2 * k + 1)) (mul U (logHorner U (k + 1) steps))

private lemma logHorner_sound {U : Interval} {u : ℝ} (hu : Contains U u) :
    ∀ steps k : ℕ,
      Contains (logHorner U k steps)
        (∑ j ∈ Finset.range steps, u ^ j / (2 * ((k + j : ℕ) : ℝ) + 1)) := by
  intro steps
  induction steps with
  | zero =>
    intro k
    simp [logHorner, Contains]
  | succ steps ih =>
    intro k
    dsimp [logHorner]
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

def negLogOneSubFast (q : ℕ) : Interval :=
  if q = 0 then { lo := 0, hi := 0 }
  else
    let K := chooseLogK q
    let den : ℤ := 2 * (qLogScale : ℤ) - (q : ℤ)
    let T : Interval := { lo := floorDiv ((q : ℤ) * Q_den) den, hi := ceilDiv ((q : ℤ) * Q_den) den }
    let S_int := mul (add T T) (logHorner (mul T T) 0 K)
    { lo := max 0 S_int.lo, hi := S_int.hi + 1 }

def LValRowInterval : List ℕ → List Interval → Interval
  | [], _ => { lo := 0, hi := 0 }
  | _, [] => { lo := 0, hi := 0 }
  | q :: qs, dx :: dxs => add (mul dx (negLogOneSubFast q)) (LValRowInterval qs dxs)

private lemma t_eq_div (q : ℕ) :
    let h : ℝ := (q : ℝ) / qLogScale
    h / (2 - h) = (q : ℝ) / (2 * (qLogScale : ℝ) - (q : ℝ)) := by
  intro h
  have hS : (qLogScale : ℝ) ≠ 0 := by norm_num [qLogScale]
  dsimp [h]
  calc ((q : ℝ) / qLogScale) / (2 - (q : ℝ) / qLogScale)
      = (((q : ℝ) / qLogScale) * qLogScale) / ((2 - (q : ℝ) / qLogScale) * qLogScale) :=
        (mul_div_mul_right _ _ hS).symm
    _ = (q : ℝ) / (2 * (qLogScale : ℝ) - (q : ℝ)) := by
        rw [div_mul_cancel₀ _ hS, sub_mul, div_mul_cancel₀ _ hS]

private lemma t_le_rat {q : ℕ} {a b : ℝ} (h5q : 5 * q ≤ 4 * qLogScale) (hb : 0 < b)
    (hle : (q : ℝ) * b ≤ a * (2 * (qLogScale : ℝ) - (q : ℝ))) :
    let h : ℝ := (q : ℝ) / qLogScale
    h / (2 - h) ≤ a / b := by
  intro h
  dsimp [h]
  rw [t_eq_div q]
  have h5qR : 5 * (q : ℝ) ≤ 4 * (qLogScale : ℝ) := by exact_mod_cast h5q
  have hscale : (qLogScale : ℝ) = 10000000 := by norm_num [qLogScale]
  have hden_pos : 0 < 2 * (qLogScale : ℝ) - (q : ℝ) := by linarith
  rw [div_le_div_iff₀ hden_pos hb]
  exact hle

private lemma tail_mono_bound {t t_max : ℝ} {K : ℕ}
    (ht0 : 0 ≤ t) (ht : t ≤ t_max) (htmax1 : t_max < 1)
    (hbound : 2 * t_max ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t_max ^ 2)) ≤ (1 : ℝ) / Q_den) :
    2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) ≤ (1 : ℝ) / Q_den := by
  have htmax0 : 0 ≤ t_max := ht0.trans ht
  have ht1 : t < 1 := ht.trans_lt htmax1
  have h1mt_pos : 0 < 1 - t ^ 2 := by
    have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr ht1) (by linarith)
  have h1mtmax_pos : 0 < 1 - t_max ^ 2 := by
    have : 1 - t_max ^ 2 = (1 - t_max) * (1 + t_max) := by ring
    rw [this]
    exact mul_pos (sub_pos.mpr htmax1) (by linarith)
  have h2K1_pos : (0 : ℝ) < (2 * K + 1 : ℝ) := by positivity
  have hden_t_pos : 0 < (2 * K + 1 : ℝ) * (1 - t ^ 2) := mul_pos h2K1_pos h1mt_pos
  have hden_max_pos : 0 < (2 * K + 1 : ℝ) * (1 - t_max ^ 2) := mul_pos h2K1_pos h1mtmax_pos
  have hpow_le : t ^ (2 * K + 1) ≤ t_max ^ (2 * K + 1) :=
    pow_le_pow_left₀ ht0 ht (2 * K + 1)
  have hsq_le : t ^ 2 ≤ t_max ^ 2 := pow_le_pow_left₀ ht0 ht 2
  have hden_le : (2 * K + 1 : ℝ) * (1 - t_max ^ 2) ≤ (2 * K + 1 : ℝ) * (1 - t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) h2K1_pos.le
  have hnum_le : 2 * t ^ (2 * K + 1) ≤ 2 * t_max ^ (2 * K + 1) := by linarith
  have hmono :
      2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) ≤
      2 * t_max ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t_max ^ 2)) := by
    rw [div_le_div_iff₀ hden_t_pos hden_max_pos]
    exact mul_le_mul hnum_le hden_le hden_max_pos.le (by positivity)
  exact hmono.trans hbound

lemma chooseLogK_tail_le {q : ℕ} (hq_pos : 0 < q) (h5q : 5 * q ≤ 4 * qLogScale) :
    let h : ℝ := (q : ℝ) / qLogScale
    let t : ℝ := h / (2 - h)
    let K := chooseLogK q
    2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) ≤ (1 : ℝ) / Q_den := by
  intro h t K
  have hq0 : q ≠ 0 := hq_pos.ne'
  have hscale : (qLogScale : ℝ) = 10000000 := by norm_num [qLogScale]
  have h5qR : 5 * (q : ℝ) ≤ 4 * (qLogScale : ℝ) := by exact_mod_cast h5q
  have ht0 : 0 ≤ t := by
    dsimp [t]
    rw [t_eq_div q]
    have hden_pos : 0 < 2 * (qLogScale : ℝ) - (q : ℝ) := by linarith
    exact div_nonneg (Nat.cast_nonneg q) hden_pos.le
  by_cases h1 : q ≤ 100
  · have hK : chooseLogK q = 4 := by
      unfold chooseLogK
      simp only [hq0, h1, ↓reduceIte]
    dsimp only [K]
    rw [hK]
    have hqR : (q : ℝ) ≤ 100 := by exact_mod_cast h1
    have ht_le : t ≤ 1 / 100000 := t_le_rat h5q (by norm_num) (by linarith)
    refine tail_mono_bound (K := 4) ht0 ht_le (by norm_num) ?_
    norm_num [Q_den]
  · by_cases h2 : q ≤ 10000
    · have hK : chooseLogK q = 6 := by
        unfold chooseLogK
        simp only [hq0, h1, h2, ↓reduceIte]
      dsimp only [K]
      rw [hK]
      have hqR : (q : ℝ) ≤ 10000 := by exact_mod_cast h2
      have ht_le : t ≤ 1 / 1000 := t_le_rat h5q (by norm_num) (by linarith)
      refine tail_mono_bound (K := 6) ht0 ht_le (by norm_num) ?_
      norm_num [Q_den]
    · by_cases h3 : q ≤ 100000
      · have hK : chooseLogK q = 8 := by
          unfold chooseLogK
          simp only [hq0, h1, h2, h3, ↓reduceIte]
        dsimp only [K]
        rw [hK]
        have hqR : (q : ℝ) ≤ 100000 := by exact_mod_cast h3
        have ht_le : t ≤ 1 / 100 := t_le_rat h5q (by norm_num) (by linarith)
        refine tail_mono_bound (K := 8) ht0 ht_le (by norm_num) ?_
        norm_num [Q_den]
      · by_cases h4 : q ≤ 500000
        · have hK : chooseLogK q = 11 := by
            unfold chooseLogK
            simp only [hq0, h1, h2, h3, h4, ↓reduceIte]
          dsimp only [K]
          rw [hK]
          have hqR : (q : ℝ) ≤ 500000 := by exact_mod_cast h4
          have ht_le : t ≤ 1 / 30 := t_le_rat h5q (by norm_num) (by linarith)
          refine tail_mono_bound (K := 11) ht0 ht_le (by norm_num) ?_
          norm_num [Q_den]
        · by_cases h5 : q ≤ 2000000
          · have hK : chooseLogK q = 18 := by
              unfold chooseLogK
              simp only [hq0, h1, h2, h3, h4, h5, ↓reduceIte]
            dsimp only [K]
            rw [hK]
            have hqR : (q : ℝ) ≤ 2000000 := by exact_mod_cast h5
            have ht_le : t ≤ 1 / 9 := t_le_rat h5q (by norm_num) (by linarith)
            refine tail_mono_bound (K := 18) ht0 ht_le (by norm_num) ?_
            norm_num [Q_den]
          · by_cases h6 : q ≤ 4000000
            · have hK : chooseLogK q = 28 := by
                unfold chooseLogK
                simp only [hq0, h1, h2, h3, h4, h5, h6, ↓reduceIte]
              dsimp only [K]
              rw [hK]
              have hqR : (q : ℝ) ≤ 4000000 := by exact_mod_cast h6
              have ht_le : t ≤ 1 / 4 := t_le_rat h5q (by norm_num) (by linarith)
              refine tail_mono_bound (K := 28) ht0 ht_le (by norm_num) ?_
              norm_num [Q_den]
            · by_cases h7 : q ≤ 6000000
              · have hK : chooseLogK q = 44 := by
                  unfold chooseLogK
                  simp only [hq0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                dsimp only [K]
                rw [hK]
                have hqR : (q : ℝ) ≤ 6000000 := by exact_mod_cast h7
                have ht_le : t ≤ 3 / 7 := t_le_rat h5q (by norm_num) (by linarith)
                refine tail_mono_bound (K := 44) ht0 ht_le (by norm_num) ?_
                norm_num [Q_den]
              · have hK : chooseLogK q = 100 := by
                  unfold chooseLogK
                  simp only [hq0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                dsimp only [K]
                rw [hK]
                have ht_le : t ≤ 2 / 3 := t_le_rat h5q (by norm_num) (by linarith)
                refine tail_mono_bound (K := 100) ht0 ht_le (by norm_num) ?_
                have h8 : (2 / 3 : ℝ) ^ 8 ≤ 1 / 25 := by norm_num
                have h200 : (2 / 3 : ℝ) ^ 200 ≤ (1 / 25 : ℝ) ^ 25 := by
                  calc (2 / 3 : ℝ) ^ 200
                      = ((2 / 3 : ℝ) ^ 8) ^ 25 := by ring
                    _ ≤ (1 / 25 : ℝ) ^ 25 := pow_le_pow_left₀ (by positivity) h8 25
                have h201 : (2 / 3 : ℝ) ^ (2 * 100 + 1) ≤ (2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25 := by
                  calc (2 / 3 : ℝ) ^ (2 * 100 + 1)
                      = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ 200 := by ring
                    _ ≤ (2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25 := by linarith
                have hden_eq : (2 * (100 : ℕ) + 1 : ℝ) * (1 - (2 / 3 : ℝ) ^ 2) = 201 * (5 / 9) := by
                  norm_num
                rw [hden_eq]
                have h1' : 2 * (2 / 3 : ℝ) ^ (2 * 100 + 1) / (201 * (5 / 9)) ≤
                    2 * ((2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25) / (201 * (5 / 9)) := by
                  linarith
                have h2' : 2 * ((2 / 3 : ℝ) * (1 / 25 : ℝ) ^ 25) / (201 * (5 / 9)) ≤ (1 : ℝ) / Q_den := by
                  norm_num [Q_den]
                exact h1'.trans h2'

lemma negLogOneSubFast_sound {q : ℕ} (h5q : 5 * q ≤ 4 * qLogScale) :
    Contains (negLogOneSubFast q) (-Real.log (1 - (q : ℝ) / qLogScale)) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [negLogOneSubFast, Contains]
  · simp only [negLogOneSubFast, hq0, ↓reduceIte]
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
    have hqScale_pos : (0 : ℝ) < (qLogScale : ℝ) := by norm_num [qLogScale]
    let h : ℝ := (q : ℝ) / qLogScale
    have hh0 : 0 ≤ h := by positivity
    have hh1 : h ≤ 4 / 5 := by
      dsimp [h]
      rw [div_le_iff₀ hqScale_pos]
      have h5qR : 5 * (q : ℝ) ≤ 4 * (qLogScale : ℝ) := by exact_mod_cast h5q
      linarith
    let t : ℝ := h / (2 - h)
    have ht_eq : t = (q : ℝ) / (2 * (qLogScale : ℝ) - (q : ℝ)) := t_eq_div q
    let K := chooseLogK q
    let den : ℤ := 2 * (qLogScale : ℤ) - (q : ℤ)
    have hden_pos : 0 < den := by
      dsimp [den, qLogScale]
      have h5q' : 5 * q ≤ 4 * 10000000 := h5q
      omega
    have hden_posR : (0 : ℝ) < (den : ℝ) := Int.cast_pos.mpr hden_pos
    have ht_den : (q : ℝ) / (den : ℝ) = t := by
      rw [ht_eq]
      have hden_eq : (den : ℝ) = 2 * (qLogScale : ℝ) - (q : ℝ) := by
        dsimp [den]
        push_cast
        ring
      rw [hden_eq]
    let T : Interval :=
      { lo := floorDiv ((q : ℤ) * Q_den) den
        hi := ceilDiv ((q : ℤ) * Q_den) den }
    have hT : Contains T t := by
      rw [← ht_den]
      constructor
      · change (floorDiv ((q : ℤ) * Q_den) den : ℝ) / (Q_den : ℝ) ≤ (q : ℝ) / (den : ℝ)
        rw [div_le_div_iff₀ Q_den_pos hden_posR]
        simpa only [Int.cast_mul, Int.cast_natCast] using
          floorDiv_sound ((q : ℤ) * Q_den) den hden_pos
      · change (q : ℝ) / (den : ℝ) ≤ (ceilDiv ((q : ℤ) * Q_den) den : ℝ) / (Q_den : ℝ)
        rw [div_le_div_iff₀ hden_posR Q_den_pos]
        simpa only [Int.cast_mul, Int.cast_natCast] using
          ceilDiv_sound ((q : ℤ) * Q_den) den hden_pos
    let S_int : Interval := mul (add T T) (logHorner (mul T T) 0 K)
    have hU := mul_sound hT hT
    have htwoT := add_sound hT hT
    have hhalf := logHorner_sound hU K 0
    have hS_int : Contains S_int
        ((t + t) * ∑ j ∈ Finset.range K, (t * t) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1)) :=
      mul_sound htwoT hhalf
    have hS_eq : (t + t) * ∑ j ∈ Finset.range K,
        (t * t) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1) =
        2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range K,
            (t + t) * ((t * t) ^ j / (2 * ((0 + j : ℕ) : ℝ) + 1))
          = ∑ j ∈ Finset.range K, 2 * (t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [zero_add, ← sq, ← pow_mul, pow_succ']
            ring
        _ = 2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1) := by
            rw [← Finset.mul_sum]
    rw [hS_eq] at hS_int
    have htaylor :
        (2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1)) ≤ -Real.log (1 - h) ∧
        -Real.log (1 - h) ≤ (2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1)) +
          2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) :=
      neg_log_one_sub_taylor_enclosure hh0 hh1 K
    have hrem : 2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) ≤ (1 : ℝ) / Q_den :=
      chooseLogK_tail_le hq_pos h5q
    have hlog_nonneg : 0 ≤ -Real.log (1 - h) := by
      have h1mh_pos : 0 < 1 - h := by linarith
      have h1mh_le : 1 - h ≤ 1 := by linarith
      linarith [Real.log_nonpos h1mh_pos.le h1mh_le]
    change Contains { lo := max 0 S_int.lo, hi := S_int.hi + 1 } (-Real.log (1 - h))
    constructor
    · change ((max 0 S_int.lo : ℤ) : ℝ) / Q_den ≤ -Real.log (1 - h)
      by_cases hmax : 0 ≤ S_int.lo
      · rw [max_eq_right hmax]
        exact hS_int.1.trans htaylor.1
      · rw [max_eq_left (le_of_not_ge hmax)]
        simpa only [Int.cast_zero, zero_div] using hlog_nonneg
    · change -Real.log (1 - h) ≤ ((S_int.hi + 1 : ℤ) : ℝ) / Q_den
      have hup : -Real.log (1 - h) ≤ (S_int.hi : ℝ) / Q_den + 1 / Q_den := by
        linarith [htaylor.2, hS_int.2, hrem]
      simpa only [Int.cast_add, Int.cast_one, add_div] using hup

lemma LValRowInterval_sound {r : List ℕ} {dxs : List Interval} {f : ℕ → ℝ}
    (hlen_r : r.length = dxs.length)
    (hbounds : ∀ j < r.length, 5 * r.getD j 0 ≤ 4 * qLogScale)
    (hdxs : ∀ j < dxs.length, Contains (dxs.getD j (ofInt 0)) (f j)) :
    Contains (LValRowInterval r dxs)
      (∑ j ∈ Finset.range r.length, f j * (-Real.log (1 - (r.getD j 0 : ℝ) / qLogScale))) := by
  induction r generalizing dxs f with
  | nil =>
    cases dxs with
    | nil =>
      simp [LValRowInterval, Contains]
    | cons dx dxs' =>
      simp at hlen_r
  | cons q qs ih =>
    cases dxs with
    | nil =>
      simp at hlen_r
    | cons dx dxs' =>
      dsimp only [LValRowInterval]
      have hlen' : qs.length = dxs'.length := by
        simpa using hlen_r
      have hq_bound : 5 * q ≤ 4 * qLogScale := by
        have h0 := hbounds 0 (by rw [List.length_cons]; omega)
        simpa only [List.getD_cons_zero] using h0
      have hdx_sound : Contains dx (f 0) := by
        have h0 := hdxs 0 (by rw [List.length_cons]; omega)
        simpa only [List.getD_cons_zero] using h0
      have hqs_bounds : ∀ j < qs.length, 5 * qs.getD j 0 ≤ 4 * qLogScale := by
        intro j hj
        have hj' := hbounds (j + 1) (by rw [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using hj'
      have hdxs'_sound : ∀ j < dxs'.length, Contains (dxs'.getD j (ofInt 0)) (f (j + 1)) := by
        intro j hj
        have hj' := hdxs (j + 1) (by rw [List.length_cons]; omega)
        simpa only [List.getD_cons_succ] using hj'
      have hhead : Contains (mul dx (negLogOneSubFast q))
          (f 0 * (-Real.log (1 - (q : ℝ) / qLogScale))) :=
        mul_sound hdx_sound (negLogOneSubFast_sound hq_bound)
      have htail : Contains (LValRowInterval qs dxs')
          (∑ j ∈ Finset.range qs.length,
            f (j + 1) * (-Real.log (1 - (qs.getD j 0 : ℝ) / qLogScale))) :=
        ih hlen' hqs_bounds hdxs'_sound
      have hsum :
          ∑ j ∈ Finset.range (q :: qs).length,
            f j * (-Real.log (1 - ((q :: qs).getD j 0 : ℝ) / qLogScale)) =
          f 0 * (-Real.log (1 - (q : ℝ) / qLogScale)) +
            ∑ j ∈ Finset.range qs.length,
              f (j + 1) * (-Real.log (1 - (qs.getD j 0 : ℝ) / qLogScale)) := by
        rw [List.length_cons, Finset.sum_range_succ', add_comm]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [hsum]
      exact add_sound hhead htail

end KomlosConjecture.Numeric.Cert.FastLog

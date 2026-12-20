import Main.Foundation.Basic
import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Numeric.Cert.BoxCoverTheory

open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals

/-- Rational margin certificate constant `δ`. -/
def deltaCertQ : ℚ := 62914839 / 100000000

/-- Real margin certificate constant `δ`. -/
noncomputable def deltaCert : ℝ := (deltaCertQ : ℝ)

/-- Exact rational form of `komlosConstant`. -/
def komlosConstantQ : ℚ := 998681 / 200000

/-- Check that a nonempty chain of rational boxes covers `[prevHi, targetHi]` with positive lower bounds. -/
def checkBoxChain (prevHi targetHi : ℚ) : List (ℚ × ℚ) → Bool
  | [] => false
  | [(lo, hi)] =>
      decide (0 < lo) && decide (lo ≤ prevHi) && decide (lo ≤ hi) && decide (targetHi ≤ hi)
  | (lo, hi) :: p' :: rest =>
      decide (0 < lo) && decide (lo ≤ prevHi) && decide (lo ≤ hi) &&
        checkBoxChain hi targetHi (p' :: rest)

/-- Check that a chain of rational boxes covers `[5 / 4, 50]`. -/
def checkBoxCover (boxes : List (ℚ × ℚ)) : Bool :=
  checkBoxChain (5 / 4) 50 boxes

lemma deltaCert_pos : 0 < deltaCert := by
  unfold deltaCert deltaCertQ
  norm_num

lemma komlosConstant_eq_rat : komlosConstant = (komlosConstantQ : ℝ) := by
  unfold komlosConstant komlosConstantQ
  norm_num

lemma checkBoxChain_sound {prevHi targetHi : ℚ} {boxes : List (ℚ × ℚ)}
    (h : checkBoxChain prevHi targetHi boxes = true) :
    ∀ z ∈ Set.Icc (prevHi : ℝ) (targetHi : ℝ),
      ∃ p ∈ boxes, 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ z ≤ (p.2 : ℝ) := by
  suffices H : ∀ (bs : List (ℚ × ℚ)) (pHi : ℚ),
      checkBoxChain pHi targetHi bs = true →
      ∀ z ∈ Set.Icc (pHi : ℝ) (targetHi : ℝ),
        ∃ p ∈ bs, 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ z ≤ (p.2 : ℝ) from
    H boxes prevHi h
  intro bs
  induction bs with
  | nil =>
    intro pHi h'
    simp [checkBoxChain] at h'
  | cons p rest ih =>
    intro pHi h' z hz
    rcases p with ⟨lo, hi⟩
    cases rest with
    | nil =>
      simp only [checkBoxChain, Bool.and_eq_true, decide_eq_true_eq] at h'
      rcases h' with ⟨⟨⟨hlo_pos, hlo_prev⟩, _⟩, htarget_hi⟩
      refine ⟨(lo, hi), by simp, ?_, ?_, ?_⟩
      · have h0 : (0 : ℝ) < (lo : ℝ) := Rat.cast_pos.mpr hlo_pos
        exact h0
      · have h1 : (lo : ℝ) ≤ (pHi : ℝ) := Rat.cast_le.mpr hlo_prev
        exact h1.trans hz.1
      · have h2 : (targetHi : ℝ) ≤ (hi : ℝ) := Rat.cast_le.mpr htarget_hi
        exact hz.2.trans h2
    | cons _ _ =>
      simp only [checkBoxChain, Bool.and_eq_true, decide_eq_true_eq] at h'
      rcases h' with ⟨⟨⟨hlo_pos, hlo_prev⟩, _⟩, hrest⟩
      by_cases hzh : z ≤ (hi : ℝ)
      · refine ⟨(lo, hi), by simp, ?_, ?_, hzh⟩
        · have h0 : (0 : ℝ) < (lo : ℝ) := Rat.cast_pos.mpr hlo_pos
          exact h0
        · have h1 : (lo : ℝ) ≤ (pHi : ℝ) := Rat.cast_le.mpr hlo_prev
          exact h1.trans hz.1
      · have hz' : z ∈ Set.Icc (hi : ℝ) (targetHi : ℝ) := ⟨le_of_not_ge hzh, hz.2⟩
        obtain ⟨q, hq_mem, hq_pos, hq_lo, hq_hi⟩ := ih hi hrest z hz'
        exact ⟨q, by simp [hq_mem], hq_pos, hq_lo, hq_hi⟩

lemma checkBoxCover_sound {boxes : List (ℚ × ℚ)} (h : checkBoxCover boxes = true) :
    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50,
      ∃ p ∈ boxes, 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ z ≤ (p.2 : ℝ) := by
  unfold checkBoxCover at h
  intro z hz
  have h54 : ((5 / 4 : ℚ) : ℝ) = (5 / 4 : ℝ) := by norm_num
  have h50 : ((50 : ℚ) : ℝ) = (50 : ℝ) := by norm_num
  rw [← h54, ← h50] at hz
  exact checkBoxChain_sound h z hz

lemma pi_div_komlosConstant_lt_delta_of_check
    (hKpos : 0 < (ofRat komlosConstantQ).lo)
    (hlt : (divPos piInterval (ofRat komlosConstantQ)).hi < (ofRat deltaCertQ).lo) :
    Real.pi / komlosConstant < deltaCert := by
  have hK : Contains (ofRat komlosConstantQ) komlosConstant := by
    rw [komlosConstant_eq_rat]
    exact ofRat_sound komlosConstantQ
  have hdiv : Contains (divPos piInterval (ofRat komlosConstantQ)) (Real.pi / komlosConstant) :=
    divPos_sound hKpos piInterval_sound hK
  exact contains_lt_of_hi_lt_lo hlt hdiv (ofRat_sound deltaCertQ)

lemma delta_lt_of_check {I : Interval} {x : ℝ}
    (hx : Contains I x) (hlt : (ofRat deltaCertQ).hi < I.lo) : deltaCert < x :=
  contains_lt_of_hi_lt_lo hlt (ofRat_sound deltaCertQ : Contains (ofRat deltaCertQ) deltaCert) hx

lemma sub_lt_delta_of_check {IA IB : Interval} {a b : ℝ}
    (ha : Contains IA a) (hb : Contains IB b)
    (hlt : (sub IB IA).hi < (ofRat deltaCertQ).lo) : b - a < deltaCert :=
  contains_lt_of_hi_lt_lo hlt (sub_sound hb ha)
    (ofRat_sound deltaCertQ : Contains (ofRat deltaCertQ) deltaCert)

end KomlosConjecture.Numeric.Cert.BoxCoverTheory

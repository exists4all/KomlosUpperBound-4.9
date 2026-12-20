import Main.Numeric.CertificateData
import Main.Numeric.Cert.BoxCoverTheory
import Mathlib.Basic.Real.Basic

namespace KomlosConjecture.Numeric.Cert.Region2CoverCheck

open KomlosConjecture.Numeric.CertificateData
open KomlosConjecture.Numeric.Cert.BoxCoverTheory

private lemma checkBoxChain_mono_prevHi {p1 p2 targetHi : ℚ} {bs : List (ℚ × ℚ)}
    (hp : p1 ≤ p2) (h : checkBoxChain p1 targetHi bs = true) :
    checkBoxChain p2 targetHi bs = true := by
  cases bs with
  | nil =>
    simp [checkBoxChain] at h
  | cons x rest =>
    rcases x with ⟨lo, hi⟩
    cases rest with
    | nil =>
      simp only [checkBoxChain, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1, le_trans h.1.1.2 hp⟩, h.1.2⟩, h.2⟩
    | cons y ys =>
      simp only [checkBoxChain, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨⟨⟨h.1.1.1, le_trans h.1.1.2 hp⟩, h.1.2⟩, h.2⟩

private lemma checkBoxChain_append (mid targetHi : ℚ) (ys : List (ℚ × ℚ))
    (hy : checkBoxChain mid targetHi ys = true) :
    ∀ (xs : List (ℚ × ℚ)) (prevHi : ℚ),
      checkBoxChain prevHi mid xs = true →
      checkBoxChain prevHi targetHi (xs ++ ys) = true := by
  cases ys with
  | nil =>
    simp [checkBoxChain] at hy
  | cons y ys' =>
    intro xs
    induction xs with
    | nil =>
      intro prevHi hx
      simp [checkBoxChain] at hx
    | cons x xs' ih =>
      intro prevHi hx
      rcases x with ⟨lo, hi⟩
      cases xs' with
      | nil =>
        simp only [List.cons_append, List.nil_append, checkBoxChain, Bool.and_eq_true,
          decide_eq_true_eq] at hx ⊢
        exact ⟨⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, checkBoxChain_mono_prevHi hx.2 hy⟩
      | cons x' rest =>
        simp only [List.cons_append, checkBoxChain, Bool.and_eq_true,
          decide_eq_true_eq] at hx ⊢
        refine ⟨⟨⟨hx.1.1.1, hx.1.1.2⟩, hx.1.2⟩, ?_⟩
        have htail := ih hi hx.2
        rwa [List.cons_append] at htail

private def chunk1 : List (ℚ × ℚ) := region2BoxesQ.take 25
private def rest1 : List (ℚ × ℚ) := region2BoxesQ.drop 25
private def chunk2 : List (ℚ × ℚ) := rest1.take 25
private def rest2 : List (ℚ × ℚ) := rest1.drop 25
private def chunk3 : List (ℚ × ℚ) := rest2.take 25
private def rest3 : List (ℚ × ℚ) := rest2.drop 25
private def chunk4 : List (ℚ × ℚ) := rest3.take 25
private def chunk5 : List (ℚ × ℚ) := rest3.drop 25

private lemma chunk1_check :
    checkBoxChain (5 / 4) (2637 / 1000) chunk1 = true := by
  decide +kernel

private lemma chunk2_check :
    checkBoxChain (2637 / 1000) (2771 / 500) chunk2 = true := by
  decide +kernel

private lemma chunk3_check :
    checkBoxChain (2771 / 500) (11623 / 1000) chunk3 = true := by
  decide +kernel

private lemma chunk4_check :
    checkBoxChain (11623 / 1000) (24353 / 1000) chunk4 = true := by
  decide +kernel

private lemma chunk5_check :
    checkBoxChain (24353 / 1000) 50 chunk5 = true := by
  decide +kernel

theorem region2BoxesQ_check : checkBoxCover region2BoxesQ = true := by
  unfold checkBoxCover
  have h45 : chunk4 ++ chunk5 = rest3 := by
    dsimp [chunk4, chunk5]
    rw [List.take_append_drop]
  have h345 : chunk3 ++ (chunk4 ++ chunk5) = rest2 := by
    rw [h45]
    dsimp [chunk3, rest3]
    rw [List.take_append_drop]
  have h2345 : chunk2 ++ (chunk3 ++ (chunk4 ++ chunk5)) = rest1 := by
    rw [h345]
    dsimp [chunk2, rest2]
    rw [List.take_append_drop]
  have h12345 : chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ chunk5))) = region2BoxesQ := by
    rw [h2345]
    dsimp [chunk1, rest1]
    rw [List.take_append_drop]
  rw [← h12345]
  have hc45 : checkBoxChain (11623 / 1000) 50 (chunk4 ++ chunk5) = true :=
    checkBoxChain_append (24353 / 1000) 50 chunk5 chunk5_check chunk4 (11623 / 1000) chunk4_check
  have hc345 : checkBoxChain (2771 / 500) 50 (chunk3 ++ (chunk4 ++ chunk5)) = true :=
    checkBoxChain_append (11623 / 1000) 50 (chunk4 ++ chunk5) hc45 chunk3 (2771 / 500) chunk3_check
  have hc2345 :
      checkBoxChain (2637 / 1000) 50 (chunk2 ++ (chunk3 ++ (chunk4 ++ chunk5))) = true :=
    checkBoxChain_append (2771 / 500) 50 (chunk3 ++ (chunk4 ++ chunk5)) hc345 chunk2
      (2637 / 1000) chunk2_check
  exact checkBoxChain_append (2637 / 1000) 50 (chunk2 ++ (chunk3 ++ (chunk4 ++ chunk5)))
    hc2345 chunk1 (5 / 4) chunk1_check

theorem region2BoxesQ_cover :
    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50,
      ∃ p ∈ region2BoxesQ, 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ z ∧ z ≤ (p.2 : ℝ) :=
  checkBoxCover_sound region2BoxesQ_check

end KomlosConjecture.Numeric.Cert.Region2CoverCheck

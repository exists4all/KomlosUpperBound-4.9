import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Foundation.Basic

/-- Map a Boolean sign to `±1 : ℝ`. -/
def signR (b : Bool) : ℝ := if b then 1 else -1

noncomputable section

/-- The target constant in the Komlós bound. -/
def komlosConstant : ℝ := (998681 : ℝ) / 200000

/-- Squared Euclidean norm of the `j`-th column of a `d × n` real matrix `A`. -/
def colSq {d n : ℕ} (A : Fin d → Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, (A i j) ^ 2

/-- Signed sum of the `i`-th row of `A` under sign assignment `ε`. -/
def signedSum {d n : ℕ} (A : Fin d → Fin n → ℝ) (ε : Fin n → Bool) (i : Fin d) : ℝ :=
  ∑ j, signR (ε j) * A i j

lemma komlosConstant_pos : 0 < komlosConstant := by
  norm_num [komlosConstant]

lemma signR_abs (b : Bool) : |signR b| = 1 := by
  cases b <;> norm_num [signR]

lemma signR_sq (b : Bool) : (signR b) ^ 2 = 1 := by
  cases b <;> norm_num [signR]

lemma signR_neg_eq (b : Bool) : signR (!b) = -signR b := by
  cases b <;> norm_num [signR]

lemma colSq_nonneg {d n : ℕ} (A : Fin d → Fin n → ℝ) (j : Fin n) : 0 ≤ colSq A j := by
  unfold colSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg (A i j)

private lemma sum_div_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  induction s using Finset.cons_induction_on with
  | empty => simp only [Finset.sum_empty, zero_div]
  | cons _ _ _ ih => simp only [Finset.sum_cons, add_div, ih]

lemma komlos_reduction :
    ((∀ {d n : ℕ}, 0 < d → 0 < n → ∀ (w : Fin n → Fin d → ℝ), (∀ j, ∑ i, (w j i) ^ 2 ≤ 1) →
      ∃ ε : Fin n → Bool, ∀ i, |∑ j, signR (ε j) * w j i| < komlosConstant) →
    ∀ {d n : ℕ} (A : Fin d → Fin n → ℝ) (K : ℝ), 0 < K → (∀ j, colSq A j ≤ K ^ 2) →
      ∃ ε : Fin n → Bool, ∀ i, |signedSum A ε i| < komlosConstant * K) := by
  intro h d n A K hK hcol
  by_cases hd : d = 0
  · subst hd
    exact ⟨fun _ => true, fun i => Fin.elim0 i⟩
  · by_cases hn : n = 0
    · subst hn
      refine ⟨fun _ => true, fun i => ?_⟩
      have hzero : signedSum A (fun _ => true) i = 0 :=
        Finset.sum_eq_zero fun j _ => Fin.elim0 j
      rw [hzero, abs_zero]
      exact mul_pos komlosConstant_pos hK
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      let w : Fin n → Fin d → ℝ := fun j i => A i j / K
      have hw : ∀ j, ∑ i, (w j i) ^ 2 ≤ 1 := by
        intro j
        calc
          ∑ i, (w j i) ^ 2 = ∑ i, (A i j) ^ 2 / K ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact div_pow (A i j) K 2
          _ = colSq A j / K ^ 2 := by
            rw [← sum_div_aux Finset.univ (fun i => (A i j) ^ 2) (K ^ 2)]
            rfl
          _ ≤ 1 := (div_le_one (pow_pos hK 2)).mpr (hcol j)
      obtain ⟨ε, hε⟩ := h hd_pos hn_pos w hw
      refine ⟨ε, fun i => ?_⟩
      have hi : |∑ j, signR (ε j) * w j i| < komlosConstant := hε i
      have hsum : ∑ j, signR (ε j) * w j i = signedSum A ε i / K := by
        calc
          ∑ j, signR (ε j) * w j i = ∑ j, (signR (ε j) * A i j) / K := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact mul_div_assoc' (signR (ε j)) (A i j) K
          _ = signedSum A ε i / K := by
            rw [← sum_div_aux Finset.univ (fun j => signR (ε j) * A i j) K]
            rfl
      rw [hsum, abs_div, abs_of_pos hK] at hi
      exact (div_lt_iff₀ hK).mp hi

end

end KomlosConjecture.Foundation.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Foundation.InnerProduct

/-- Euclidean inner product on `Fin d → ℝ`. -/
def eucDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, x i * y i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def eucSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i, (x i) ^ 2

/-- `i`-th standard basis vector in `Fin d → ℝ`. -/
def stdBasis {d : ℕ} (i : Fin d) : Fin d → ℝ :=
  fun k => if k = i then 1 else 0

private lemma mul_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    c * s.sum (fun i => f i) = s.sum (fun i => c * f i) := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

lemma eucDot_comm {d : ℕ} (x y : Fin d → ℝ) : eucDot x y = eucDot y x := by
  unfold eucDot
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_comm (x i) (y i)

lemma eucDot_self {d : ℕ} (x : Fin d → ℝ) : eucDot x x = eucSq x := by
  unfold eucDot eucSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma eucSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucSq x := by
  unfold eucSq
  exact Finset.sum_nonneg fun i _ => by positivity

lemma eucDot_zero_left {d : ℕ} (y : Fin d → ℝ) : eucDot 0 y = 0 := by
  simp [eucDot]

lemma eucDot_zero_right {d : ℕ} (x : Fin d → ℝ) : eucDot x 0 = 0 := by
  simp [eucDot]

lemma eucDot_add_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    eucDot (x₁ + x₂) y = eucDot x₁ y + eucDot x₂ y := by
  unfold eucDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  ring

lemma eucDot_add_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    eucDot x (y₁ + y₂) = eucDot x y₁ + eucDot x y₂ := by
  rw [eucDot_comm, eucDot_add_left, eucDot_comm x y₁, eucDot_comm x y₂]

lemma eucDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot (c • x) y = c * eucDot x y := by
  unfold eucDot
  rw [mul_sum_finset]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

lemma eucDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot x (c • y) = c * eucDot x y := by
  rw [eucDot_comm x (c • y), eucDot_smul_left, eucDot_comm y x]

lemma eucDot_neg_left {d : ℕ} (x y : Fin d → ℝ) : eucDot (-x) y = -eucDot x y := by
  unfold eucDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.neg_apply]
  ring

lemma eucDot_neg_right {d : ℕ} (x y : Fin d → ℝ) : eucDot x (-y) = -eucDot x y := by
  rw [eucDot_comm x (-y), eucDot_neg_left, eucDot_comm y x]

lemma eucDot_sub_left {d : ℕ} (x₁ x₂ y : Fin d → ℝ) :
    eucDot (x₁ - x₂) y = eucDot x₁ y - eucDot x₂ y := by
  unfold eucDot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply]
  ring

lemma eucDot_sub_right {d : ℕ} (x y₁ y₂ : Fin d → ℝ) :
    eucDot x (y₁ - y₂) = eucDot x y₁ - eucDot x y₂ := by
  rw [eucDot_comm x (y₁ - y₂), eucDot_sub_left, eucDot_comm y₁ x, eucDot_comm y₂ x]

lemma eucDot_stdBasis_left {d : ℕ} (i : Fin d) (y : Fin d → ℝ) :
    eucDot (stdBasis i) y = y i := by
  unfold eucDot stdBasis
  have h : ∑ k : Fin d, (if k = i then (1 : ℝ) else 0) * y k =
      (if i = i then (1 : ℝ) else 0) * y i := by
    refine Finset.sum_eq_single i ?_ ?_
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h]
  simp

lemma eucDot_stdBasis_right {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    eucDot x (stdBasis i) = x i := by
  rw [eucDot_comm, eucDot_stdBasis_left]

lemma eucDot_cauchy_schwarz {d : ℕ} (x y : Fin d → ℝ) :
    (eucDot x y) ^ 2 ≤ eucSq x * eucSq y := by
  by_cases hy : eucSq y = 0
  · have hy' : ∑ i : Fin d, (y i) ^ 2 = 0 := hy
    have hsq : ∀ i ∈ (Finset.univ : Finset (Fin d)), (y i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).mp hy'
    have hy0 : ∀ i : Fin d, y i = 0 := fun i => by
      have hi : y i * y i = 0 := by
        rw [← sq]
        exact hsq i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h | h <;> exact h
    have hdot : eucDot x y = 0 := by
      unfold eucDot
      exact Finset.sum_eq_zero fun i _ => by rw [hy0 i, mul_zero]
    exact le_of_eq (by rw [hdot, hy]; ring)
  · have hy_pos : 0 < eucSq y := lt_of_le_of_ne (eucSq_nonneg y) (Ne.symm hy)
    have h0 : 0 ≤ eucSq (eucSq y • x - eucDot x y • y) := eucSq_nonneg _
    have hexp : eucSq (eucSq y • x - eucDot x y • y) =
        eucSq y * (eucSq x * eucSq y - (eucDot x y) ^ 2) := by
      rw [← eucDot_self, eucDot_sub_left, eucDot_sub_right, eucDot_sub_right,
        eucDot_smul_left, eucDot_smul_left, eucDot_smul_left, eucDot_smul_left,
        eucDot_smul_right, eucDot_smul_right, eucDot_smul_right, eucDot_smul_right,
        eucDot_self, eucDot_self, eucDot_comm y x]
      ring
    rw [hexp] at h0
    by_contra hlt
    have hneg : eucSq x * eucSq y - (eucDot x y) ^ 2 < 0 := by linarith
    have hprod : eucSq y * (eucSq x * eucSq y - (eucDot x y) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hy_pos hneg
    linarith

lemma continuous_eucDot_right {d : ℕ} (θ : Fin d → ℝ) :
    Continuous (fun y => eucDot θ y) := by
  unfold eucDot
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_apply i)

lemma continuous_eucDot_left {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun θ => eucDot θ y) := by
  unfold eucDot
  apply continuous_finsetSum
  intro i _
  exact (continuous_apply i).mul continuous_const

end KomlosConjecture.Foundation.InnerProduct

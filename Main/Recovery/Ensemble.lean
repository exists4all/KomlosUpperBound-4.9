import Main.Foundation.InnerProduct
import Main.Recovery.SupportFunctional
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Recovery.Ensemble

open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Recovery.SupportFunctional

set_option linter.dupNamespace false in
/-- A finite ensemble of centrally symmetric compact convex bodies with nonnegative weights
summing to `1`. -/
structure Ensemble (d : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  weight : Idx → ℝ
  body : Idx → SymBody d
  weight_nonneg : ∀ a, 0 ≤ weight a
  sum_weight : ∑ a : Idx, weight a = 1

attribute [instance] Ensemble.fintype

private lemma mul_sum_finset {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, mul_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih]

private lemma sum_mul_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
  rw [mul_comm, mul_sum_finset]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

private lemma sum_filter_eq_of_subsingleton {α M : Type*} [AddCommMonoid M]
    (s : Finset α) (p : α → Prop) (d₁ d₂ : DecidablePred p) (f : α → M) :
    ∑ x ∈ @Finset.filter α p d₁ s, f x = ∑ x ∈ @Finset.filter α p d₂ s, f x := by
  have h : d₁ = d₂ := funext fun x => Subsingleton.elim (d₁ x) (d₂ x)
  rw [h]

/-- Averaged support functional `H(θ) = ∑ a, w_a * h_{K_a}(θ)` of an ensemble. -/
noncomputable def avgSupportFun {d : ℕ} (E : Ensemble d) (θ : Fin d → ℝ) : ℝ :=
  ∑ a : E.Idx, E.weight a * supportFun (E.body a).carrier θ

/-- Half-space feasible body `K(H) = {y | ∀ θ, ⟨θ, y⟩ ≤ H(θ)}`. -/
def feasibleBody {d : ℕ} (H : (Fin d → ℝ) → ℝ) : Set (Fin d → ℝ) :=
  {y | ∀ θ, eucDot θ y ≤ H θ}

/-- The singleton ensemble supported on the `[-π, π]^d` cube with weight `1`. -/
noncomputable def singletonCubeEnsemble (d : ℕ) : Ensemble d where
  Idx := Unit
  weight := fun _ => 1
  body := fun _ => piCube d
  weight_nonneg := fun _ => zero_le_one
  sum_weight := by
    rw [Fintype.sum_unique]

open Classical in
/-- One-column transition between parent and child ensembles along a direction `w`. -/
structure EnsembleTransition {d : ℕ} (parent child : Ensemble d) (w : Fin d → ℝ) where
  parentMap : child.Idx → parent.Idx
  T : child.Idx → ℝ
  L : child.Idx → ℝ
  T_nonneg : ∀ b, 0 ≤ T b
  L_nonneg : ∀ b, 0 ≤ L b
  marginal_eq : ∀ a : parent.Idx,
    ∑ b ∈ Finset.univ.filter (fun b => parentMap b = a), child.weight b = parent.weight a
  support_contain : ∀ b : child.Idx, ∀ y ∈ (child.body b).carrier,
    ∃ s : ℝ, |s| ≤ L b ∧ ∀ t : ℝ, |t| ≤ T b →
      y + s • w + t • w ∈ (parent.body (parentMap b)).carrier

/-- Average inner shift parameter `∑ b, w_b * T_b` of an `EnsembleTransition`. -/
noncomputable def avgT {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) : ℝ :=
  ∑ b : child.Idx, child.weight b * tr.T b

/-- Average outer shift parameter `∑ b, w_b * L_b` of an `EnsembleTransition`. -/
noncomputable def avgL {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) : ℝ :=
  ∑ b : child.Idx, child.weight b * tr.L b

lemma avgSupportFun_nonneg {d : ℕ} (E : Ensemble d) (θ : Fin d → ℝ) :
    0 ≤ avgSupportFun E θ := by
  unfold avgSupportFun
  refine Finset.sum_nonneg fun a _ => ?_
  exact mul_nonneg (E.weight_nonneg a) (supportFun_nonneg (E.body a) θ)

lemma avgSupportFun_smul_nonneg {d : ℕ} (E : Ensemble d) {c : ℝ} (hc : 0 ≤ c) (θ : Fin d → ℝ) :
    avgSupportFun E (c • θ) = c * avgSupportFun E θ := by
  unfold avgSupportFun
  rw [mul_sum_finset]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [supportFun_smul_nonneg (E.body a).nonempty (E.body a).isCompact hc θ]
  ring

lemma avgSupportFun_add_le {d : ℕ} (E : Ensemble d) (θ φ : Fin d → ℝ) :
    avgSupportFun E (θ + φ) ≤ avgSupportFun E θ + avgSupportFun E φ := by
  unfold avgSupportFun
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hle := supportFun_add_le (E.body a).nonempty (E.body a).isCompact θ φ
  have hmul := mul_le_mul_of_nonneg_left hle (E.weight_nonneg a)
  linarith

lemma avgSupportFun_neg {d : ℕ} (E : Ensemble d) (θ : Fin d → ℝ) :
    avgSupportFun E (-θ) = avgSupportFun E θ := by
  unfold avgSupportFun
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [supportFun_neg (E.body a).symm θ]

lemma zero_mem_feasibleBody {d : ℕ} (E : Ensemble d) :
    (0 : Fin d → ℝ) ∈ feasibleBody (avgSupportFun E) := by
  intro θ
  rw [eucDot_zero_right]
  exact avgSupportFun_nonneg E θ

lemma avgSupportFun_singletonCube {d : ℕ} (θ : Fin d → ℝ) :
    avgSupportFun (singletonCubeEnsemble d) θ = supportFun (piCubeSet d) θ := by
  unfold avgSupportFun singletonCubeEnsemble
  dsimp only
  rw [Fintype.sum_unique, one_mul]
  rfl

lemma piCube_feasible_abs_le {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ feasibleBody (avgSupportFun (singletonCubeEnsemble d))) (i : Fin d) :
    |y i| ≤ Real.pi := by
  have h1 : y i ≤ Real.pi := by
    have hle := hy (stdBasis i)
    rw [eucDot_stdBasis_left, avgSupportFun_singletonCube, supportFun_piCube_stdBasis] at hle
    exact hle
  have h2 : -y i ≤ Real.pi := by
    have hle := hy (-stdBasis i)
    rw [eucDot_neg_left, eucDot_stdBasis_left, avgSupportFun_singletonCube,
      supportFun_piCube_neg_stdBasis] at hle
    exact hle
  exact abs_le.mpr ⟨by linarith, h1⟩

lemma sum_parentMap_eq {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) (g : parent.Idx → ℝ) :
    ∑ b : child.Idx, child.weight b * g (tr.parentMap b) =
      ∑ a : parent.Idx, parent.weight a * g a := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ : Finset child.Idx) tr.parentMap
    (fun b => child.weight b * g (tr.parentMap b))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hterm (dec : DecidablePred (fun b => tr.parentMap b = a)) :
      ∑ b ∈ @Finset.filter child.Idx (fun b => tr.parentMap b = a) dec Finset.univ,
          child.weight b * g (tr.parentMap b) =
        parent.weight a * g a := by
    have hcongr :
        ∑ b ∈ @Finset.filter child.Idx (fun b => tr.parentMap b = a) dec Finset.univ,
            child.weight b * g (tr.parentMap b) =
          ∑ b ∈ @Finset.filter child.Idx (fun b => tr.parentMap b = a) dec Finset.univ,
            child.weight b * g a := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have heq : tr.parentMap b = a :=
        ((@Finset.mem_filter child.Idx (fun b => tr.parentMap b = a) dec Finset.univ b).mp hb).2
      rw [heq]
    rw [hcongr, ← sum_mul_finset]
    have hmarg :
        ∑ b ∈ @Finset.filter child.Idx (fun b => tr.parentMap b = a) dec Finset.univ,
            child.weight b =
          parent.weight a :=
      (sum_filter_eq_of_subsingleton Finset.univ (fun b => tr.parentMap b = a) dec _
        (fun b => child.weight b)).trans (tr.marginal_eq a)
    rw [hmarg]
  exact hterm _

lemma avgSupportFun_le_of_transition {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) (θ : Fin d → ℝ) :
    avgSupportFun child θ ≤ avgSupportFun parent θ + |eucDot θ w| * (avgL tr - avgT tr) := by
  have h_body (b : child.Idx) :
      supportFun (child.body b).carrier θ ≤
        supportFun (parent.body (tr.parentMap b)).carrier θ +
          |eucDot θ w| * (tr.L b - tr.T b) := by
    refine supportFun_le (child.body b).nonempty fun y hy => ?_
    obtain ⟨s, hs_abs, hs_mem⟩ := tr.support_contain b y hy
    let t : ℝ := if 0 ≤ eucDot θ w then tr.T b else -tr.T b
    have ht_abs : |t| ≤ tr.T b := by
      by_cases hsign : 0 ≤ eucDot θ w
      · dsimp only [t]
        rw [ite_eq_left hsign, abs_of_nonneg (tr.T_nonneg b)]
      · dsimp only [t]
        rw [ite_eq_right hsign, abs_neg, abs_of_nonneg (tr.T_nonneg b)]
    have ht_mul : t * eucDot θ w = tr.T b * |eucDot θ w| := by
      by_cases hsign : 0 ≤ eucDot θ w
      · dsimp only [t]
        rw [ite_eq_left hsign, abs_of_nonneg hsign]
      · have hle : eucDot θ w ≤ 0 := le_of_not_ge hsign
        dsimp only [t]
        rw [ite_eq_right hsign, abs_of_nonpos hle]
        ring
    have hmem : y + s • w + t • w ∈ (parent.body (tr.parentMap b)).carrier :=
      hs_mem t ht_abs
    have hdot :
        eucDot θ y + s * eucDot θ w + t * eucDot θ w ≤
          supportFun (parent.body (tr.parentMap b)).carrier θ := by
      have hle := le_supportFun (parent.body (tr.parentMap b)).isCompact (θ := θ) hmem
      rwa [eucDot_add_right, eucDot_add_right, eucDot_smul_right, eucDot_smul_right] at hle
    have hs_bound : -(s * eucDot θ w) ≤ tr.L b * |eucDot θ w| := by
      calc
        -(s * eucDot θ w) ≤ |s * eucDot θ w| := neg_le_abs (s * eucDot θ w)
        _ = |s| * |eucDot θ w| := abs_mul s (eucDot θ w)
        _ ≤ tr.L b * |eucDot θ w| :=
          mul_le_mul_of_nonneg_right hs_abs (abs_nonneg (eucDot θ w))
    have hring :
        |eucDot θ w| * (tr.L b - tr.T b) =
          tr.L b * |eucDot θ w| - tr.T b * |eucDot θ w| := by ring
    linarith
  have hterm (b : child.Idx) :
      child.weight b * supportFun (child.body b).carrier θ ≤
        child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
          |eucDot θ w| * (child.weight b * tr.L b - child.weight b * tr.T b) := by
    have hmul := mul_le_mul_of_nonneg_left (h_body b) (child.weight_nonneg b)
    have hring :
        child.weight b *
            (supportFun (parent.body (tr.parentMap b)).carrier θ +
              |eucDot θ w| * (tr.L b - tr.T b)) =
          child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
            |eucDot θ w| * (child.weight b * tr.L b - child.weight b * tr.T b) := by
      ring
    linarith
  unfold avgSupportFun avgL avgT
  calc
    ∑ b : child.Idx, child.weight b * supportFun (child.body b).carrier θ
      ≤ ∑ b : child.Idx,
          (child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
            |eucDot θ w| * (child.weight b * tr.L b - child.weight b * tr.T b)) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : child.Idx,
          child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ) +
          ∑ b : child.Idx,
            |eucDot θ w| * (child.weight b * tr.L b - child.weight b * tr.T b) :=
        Finset.sum_add_distrib
    _ = (∑ a : parent.Idx, parent.weight a * supportFun (parent.body a).carrier θ) +
          |eucDot θ w| *
            ∑ b : child.Idx, (child.weight b * tr.L b - child.weight b * tr.T b) := by
        rw [sum_parentMap_eq tr (fun a => supportFun (parent.body a).carrier θ), ← mul_sum_finset]
    _ = (∑ a : parent.Idx, parent.weight a * supportFun (parent.body a).carrier θ) +
          |eucDot θ w| *
            (∑ b : child.Idx, child.weight b * tr.L b -
              ∑ b : child.Idx, child.weight b * tr.T b) := by
        rw [Finset.sum_sub_distrib]

lemma avgSupportFun_add_le_of_transition {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) {θ φ : Fin d → ℝ}
    (hθ : eucDot θ w = 1) (hφ : eucDot φ w = -1) :
    avgSupportFun child (θ + φ) ≤ avgSupportFun parent θ + avgSupportFun parent φ - 2 * avgT tr := by
  have h_body (b : child.Idx) :
      supportFun (child.body b).carrier (θ + φ) ≤
        supportFun (parent.body (tr.parentMap b)).carrier θ +
          supportFun (parent.body (tr.parentMap b)).carrier φ - 2 * tr.T b := by
    refine supportFun_le (child.body b).nonempty fun y hy => ?_
    obtain ⟨s, _, hs_mem⟩ := tr.support_contain b y hy
    have ht_pos : |tr.T b| ≤ tr.T b := by
      rw [abs_of_nonneg (tr.T_nonneg b)]
    have ht_neg : |-tr.T b| ≤ tr.T b := by
      rw [abs_neg, abs_of_nonneg (tr.T_nonneg b)]
    have hmem_pos : y + s • w + tr.T b • w ∈ (parent.body (tr.parentMap b)).carrier :=
      hs_mem (tr.T b) ht_pos
    have hmem_neg : y + s • w + (-tr.T b) • w ∈ (parent.body (tr.parentMap b)).carrier :=
      hs_mem (-tr.T b) ht_neg
    have hdot_θ :
        eucDot θ y + s + tr.T b ≤ supportFun (parent.body (tr.parentMap b)).carrier θ := by
      have hle := le_supportFun (parent.body (tr.parentMap b)).isCompact (θ := θ) hmem_pos
      rw [eucDot_add_right, eucDot_add_right, eucDot_smul_right, eucDot_smul_right, hθ] at hle
      linarith
    have hdot_φ :
        eucDot φ y - s + tr.T b ≤ supportFun (parent.body (tr.parentMap b)).carrier φ := by
      have hle := le_supportFun (parent.body (tr.parentMap b)).isCompact (θ := φ) hmem_neg
      rw [eucDot_add_right, eucDot_add_right, eucDot_smul_right, eucDot_smul_right, hφ] at hle
      linarith
    rw [eucDot_add_left]
    linarith
  have hterm (b : child.Idx) :
      child.weight b * supportFun (child.body b).carrier (θ + φ) ≤
        child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
          child.weight b * supportFun (parent.body (tr.parentMap b)).carrier φ -
          2 * (child.weight b * tr.T b) := by
    have hmul := mul_le_mul_of_nonneg_left (h_body b) (child.weight_nonneg b)
    have hring :
        child.weight b *
            (supportFun (parent.body (tr.parentMap b)).carrier θ +
              supportFun (parent.body (tr.parentMap b)).carrier φ - 2 * tr.T b) =
          child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
            child.weight b * supportFun (parent.body (tr.parentMap b)).carrier φ -
            2 * (child.weight b * tr.T b) := by
      ring
    linarith
  unfold avgSupportFun avgT
  calc
    ∑ b : child.Idx, child.weight b * supportFun (child.body b).carrier (θ + φ)
      ≤ ∑ b : child.Idx,
          (child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ +
            child.weight b * supportFun (parent.body (tr.parentMap b)).carrier φ -
            2 * (child.weight b * tr.T b)) :=
        Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : child.Idx,
          child.weight b * supportFun (parent.body (tr.parentMap b)).carrier θ) +
          (∑ b : child.Idx,
            child.weight b * supportFun (parent.body (tr.parentMap b)).carrier φ) -
          2 * ∑ b : child.Idx, child.weight b * tr.T b := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_sum_finset]
    _ = (∑ a : parent.Idx, parent.weight a * supportFun (parent.body a).carrier θ) +
          (∑ a : parent.Idx, parent.weight a * supportFun (parent.body a).carrier φ) -
          2 * ∑ b : child.Idx, child.weight b * tr.T b := by
        rw [sum_parentMap_eq tr (fun a => supportFun (parent.body a).carrier θ),
          sum_parentMap_eq tr (fun a => supportFun (parent.body a).carrier φ)]

end KomlosConjecture.Recovery.Ensemble

import Main.Foundation.InnerProduct
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Recovery.SupportFunctional

open KomlosConjecture.Foundation.InnerProduct

/-- A nonempty compact centrally symmetric convex body in `Fin d → ℝ`. -/
structure SymBody (d : ℕ) where
  carrier : Set (Fin d → ℝ)
  nonempty : carrier.Nonempty
  isCompact : IsCompact carrier
  convex : Convex ℝ carrier
  symm : ∀ y ∈ carrier, -y ∈ carrier

/-- The support functional `h_K(θ) = sup_{y ∈ K} ⟨θ, y⟩` of a set `K ⊆ ℝ^d`. -/
noncomputable def supportFun {d : ℕ} (K : Set (Fin d → ℝ)) (θ : Fin d → ℝ) : ℝ :=
  sSup ((fun y => eucDot θ y) '' K)

/-- The `d`-dimensional cube `[-π, π]^d`. -/
def piCubeSet (d : ℕ) : Set (Fin d → ℝ) :=
  {y | ∀ i, |y i| ≤ Real.pi}

private lemma piCubeSet_eq_pi (d : ℕ) :
    piCubeSet d = Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi) := by
  ext y
  constructor
  · intro hy i _
    exact abs_le.mp (hy i)
  · intro hy i
    exact abs_le.mpr (hy i (Set.mem_univ i))

/-- The `d`-dimensional cube `[-π, π]^d` as a centrally symmetric compact convex body. -/
def piCube (d : ℕ) : SymBody d where
  carrier := piCubeSet d
  nonempty := ⟨0, fun _ => by rw [Pi.zero_apply, abs_zero]; exact Real.pi_nonneg⟩
  isCompact := by
    rw [piCubeSet_eq_pi]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  convex := by
    rw [piCubeSet_eq_pi]
    exact convex_pi (fun _ _ => convex_Icc (-Real.pi) Real.pi)
  symm := fun y hy i => by
    rw [Pi.neg_apply, abs_neg]
    exact hy i

lemma symBody_zero_mem {d : ℕ} (K : SymBody d) : (0 : Fin d → ℝ) ∈ K.carrier := by
  obtain ⟨y, hy⟩ := K.nonempty
  have hny : -y ∈ K.carrier := K.symm y hy
  have hmem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) ∈ K.carrier :=
    (convex_iff_add_mem.mp K.convex) hy hny
      (show (0 : ℝ) ≤ 1 / 2 by positivity)
      (show (0 : ℝ) ≤ 1 / 2 by positivity)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by linarith)
  have hzero : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    linarith
  rwa [hzero] at hmem

lemma supportFun_bddAbove {d : ℕ} {K : Set (Fin d → ℝ)} (hc : IsCompact K) (θ : Fin d → ℝ) :
    BddAbove ((fun y => eucDot θ y) '' K) := by
  have hcont : ContinuousOn (fun y => eucDot θ y) K := (continuous_eucDot_right θ).continuousOn
  exact hc.bddAbove_image hcont

lemma supportFun_exists_mem {d : ℕ} {K : Set (Fin d → ℝ)} (hne : K.Nonempty) (hc : IsCompact K)
    (θ : Fin d → ℝ) : ∃ y ∈ K, eucDot θ y = supportFun K θ := by
  have hcont : ContinuousOn (fun y => eucDot θ y) K := (continuous_eucDot_right θ).continuousOn
  obtain ⟨y, hy, hy_eq⟩ := hc.exists_sSup_image_eq hne hcont
  exact ⟨y, hy, hy_eq.symm⟩

lemma le_supportFun {d : ℕ} {K : Set (Fin d → ℝ)} (hc : IsCompact K) {θ y : Fin d → ℝ}
    (hy : y ∈ K) : eucDot θ y ≤ supportFun K θ :=
  le_csSup (supportFun_bddAbove hc θ) ⟨y, hy, rfl⟩

lemma supportFun_le {d : ℕ} {K : Set (Fin d → ℝ)} (hne : K.Nonempty) {θ : Fin d → ℝ} {b : ℝ}
    (hb : ∀ y ∈ K, eucDot θ y ≤ b) : supportFun K θ ≤ b := by
  obtain ⟨y₀, hy₀⟩ := hne
  refine csSup_le ⟨eucDot θ y₀, y₀, hy₀, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hb y hy

lemma supportFun_smul_nonneg {d : ℕ} {K : Set (Fin d → ℝ)} (hne : K.Nonempty) (hc : IsCompact K)
    {c : ℝ} (hc0 : 0 ≤ c) (θ : Fin d → ℝ) :
    supportFun K (c • θ) = c * supportFun K θ := by
  refine le_antisymm ?_ ?_
  · refine supportFun_le hne fun y hy => ?_
    rw [eucDot_smul_left]
    exact mul_le_mul_of_nonneg_left (le_supportFun hc (θ := θ) hy) hc0
  · obtain ⟨y, hy, hy_eq⟩ := supportFun_exists_mem hne hc θ
    rw [← hy_eq, ← eucDot_smul_left]
    exact le_supportFun hc hy

lemma supportFun_add_le {d : ℕ} {K : Set (Fin d → ℝ)} (hne : K.Nonempty) (hc : IsCompact K)
    (θ φ : Fin d → ℝ) : supportFun K (θ + φ) ≤ supportFun K θ + supportFun K φ := by
  obtain ⟨y, hy, hy_eq⟩ := supportFun_exists_mem hne hc (θ + φ)
  rw [← hy_eq, eucDot_add_left]
  exact add_le_add (le_supportFun hc (θ := θ) hy) (le_supportFun hc (θ := φ) hy)

lemma supportFun_neg {d : ℕ} {K : Set (Fin d → ℝ)} (hsymm : ∀ y ∈ K, -y ∈ K) (θ : Fin d → ℝ) :
    supportFun K (-θ) = supportFun K θ := by
  unfold supportFun
  congr 1
  ext r
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-y, hsymm y hy, ?_⟩
    dsimp only
    rw [eucDot_neg_right, eucDot_neg_left]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨-y, hsymm y hy, ?_⟩
    dsimp only
    rw [eucDot_neg_left, eucDot_neg_right, neg_neg]

lemma supportFun_nonneg {d : ℕ} (K : SymBody d) (θ : Fin d → ℝ) :
    0 ≤ supportFun K.carrier θ := by
  calc
    (0 : ℝ) = eucDot θ 0 := (eucDot_zero_right θ).symm
    _ ≤ supportFun K.carrier θ := le_supportFun K.isCompact (symBody_zero_mem K)

lemma supportFun_piCube_stdBasis {d : ℕ} (i : Fin d) :
    supportFun (piCubeSet d) (stdBasis i) = Real.pi := by
  refine le_antisymm ?_ ?_
  · refine supportFun_le (K := piCubeSet d) (piCube d).nonempty fun y hy => ?_
    rw [eucDot_stdBasis_left]
    exact (le_abs_self (y i)).trans (hy i)
  · have hy : Real.pi • stdBasis i ∈ piCubeSet d := by
      intro k
      rw [Pi.smul_apply, smul_eq_mul, stdBasis]
      by_cases hki : k = i
      · rw [ite_eq_left hki, mul_one, abs_of_nonneg Real.pi_nonneg]
      · rw [ite_eq_right hki, mul_zero, abs_zero]
        exact Real.pi_nonneg
    have hdot : eucDot (stdBasis i) (Real.pi • stdBasis i) = Real.pi := by
      rw [eucDot_stdBasis_left, Pi.smul_apply, smul_eq_mul, stdBasis, ite_eq_left rfl, mul_one]
    calc
      Real.pi = eucDot (stdBasis i) (Real.pi • stdBasis i) := hdot.symm
      _ ≤ supportFun (piCubeSet d) (stdBasis i) :=
        le_supportFun (K := piCubeSet d) (piCube d).isCompact hy

lemma supportFun_piCube_neg_stdBasis {d : ℕ} (i : Fin d) :
    supportFun (piCubeSet d) (-stdBasis i) = Real.pi := by
  rw [supportFun_neg (K := piCubeSet d) (piCube d).symm]
  exact supportFun_piCube_stdBasis i

end KomlosConjecture.Recovery.SupportFunctional

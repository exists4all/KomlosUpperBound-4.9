import Main.Foundation.Basic
import Main.Foundation.InnerProduct
import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Main.Recovery.SupportFunctional
import Main.Recovery.Ensemble
import Main.Numeric.ScalarComparison
import Main.Recovery.CommonSign
import Main.Init.CosineND
import Main.Propagation.FiniteEnsemble
import Main.Init.PotentialsInit
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Assembly.MatrixTheorem

open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Recovery.SupportFunctional
open KomlosConjecture.Recovery.Ensemble
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Recovery.CommonSign
open KomlosConjecture.Init.CosineND
open KomlosConjecture.Propagation.FiniteEnsemble
open KomlosConjecture.Init.PotentialsInit

/-- The initial singleton density ensemble supported on the product cosine density on `[-π, π]^d`. -/
noncomputable def initCosineEnsemble (d : ℕ) : DensityEnsemble d where
  Idx := Unit
  weight := fun _ => 1
  density := fun _ => prodCosine (d := d)
  weight_nonneg := fun _ => zero_le_one
  sum_weight := by
    rw [Fintype.sum_unique]
  admissible := fun _ => prodCosine_admissible
  even := fun _ => prodCosine_even
  mass_eq_one := fun _ => prodCosine_mass_eq_one d

/-- The underlying geometric ensemble of `initCosineEnsemble d` is `singletonCubeEnsemble d`. -/
lemma initCosineEnsemble_toEnsemble (d : ℕ) :
    (initCosineEnsemble d).toEnsemble = singletonCubeEnsemble d := by
  have hsym : ∀ (b₁ b₂ : SymBody d), b₁.carrier = b₂.carrier → b₁ = b₂ := by
    intro b₁ b₂ h
    cases b₁
    cases b₂
    dsimp only at h
    subst h
    rfl
  have hmk :
      ∀ (I₁ : Type) [ft₁ : Fintype I₁] (w₁ : I₁ → ℝ) (b₁ : I₁ → SymBody d)
        (hwn₁ : ∀ a, 0 ≤ w₁ a) (hs₁ : ∑ a : I₁, w₁ a = 1)
        (I₂ : Type) [ft₂ : Fintype I₂] (w₂ : I₂ → ℝ) (b₂ : I₂ → SymBody d)
        (hwn₂ : ∀ a, 0 ≤ w₂ a) (hs₂ : ∑ a : I₂, w₂ a = 1),
        I₁ = Unit → I₂ = Unit →
        (∀ a : I₁, w₁ a = 1) → (∀ a : I₂, w₂ a = 1) →
        (∀ a : I₁, (b₁ a).carrier = piCubeSet d) →
        (∀ a : I₂, (b₂ a).carrier = piCubeSet d) →
        @Ensemble.mk d I₁ ft₁ w₁ b₁ hwn₁ hs₁ = @Ensemble.mk d I₂ ft₂ w₂ b₂ hwn₂ hs₂ := by
    intro I₁ ft₁ w₁ b₁ hwn₁ hs₁ I₂ ft₂ w₂ b₂ hwn₂ hs₂ hI₁ hI₂ hw₁ hw₂ hb₁ hb₂
    subst hI₁
    subst hI₂
    have hft : ft₁ = ft₂ := Subsingleton.elim ft₁ ft₂
    subst hft
    have hw : w₁ = w₂ := funext fun a => (hw₁ a).trans (hw₂ a).symm
    subst hw
    have hb : b₁ = b₂ := funext fun a => hsym (b₁ a) (b₂ a) ((hb₁ a).trans (hb₂ a).symm)
    subst hb
    rfl
  exact @hmk
    (initCosineEnsemble d).toEnsemble.Idx
    (initCosineEnsemble d).toEnsemble.fintype
    (initCosineEnsemble d).toEnsemble.weight
    (initCosineEnsemble d).toEnsemble.body
    (initCosineEnsemble d).toEnsemble.weight_nonneg
    (initCosineEnsemble d).toEnsemble.sum_weight
    (singletonCubeEnsemble d).Idx
    (singletonCubeEnsemble d).fintype
    (singletonCubeEnsemble d).weight
    (singletonCubeEnsemble d).body
    (singletonCubeEnsemble d).weight_nonneg
    (singletonCubeEnsemble d).sum_weight
    rfl rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => prodCosine_suppBody_eq_piCube d) (fun _ => rfl)

private def transCast {d : ℕ} {p₁ p₂ c₁ c₂ : Ensemble d} {w₁ w₂ : Fin d → ℝ}
    (hp : p₁ = p₂) (hc : c₁ = c₂) (hw : w₁ = w₂)
    (tr : EnsembleTransition p₁ c₁ w₁) :
    EnsembleTransition p₂ c₂ w₂ := by
  cases hp
  cases hc
  cases hw
  exact tr

private lemma avgT_transCast {d : ℕ} {p₁ p₂ c₁ c₂ : Ensemble d} {w₁ w₂ : Fin d → ℝ}
    (hp : p₁ = p₂) (hc : c₁ = c₂) (hw : w₁ = w₂)
    (tr : EnsembleTransition p₁ c₁ w₁) :
    avgT (transCast hp hc hw tr) = avgT tr := by
  cases hp
  cases hc
  cases hw
  rfl

private lemma avgL_transCast {d : ℕ} {p₁ p₂ c₁ c₂ : Ensemble d} {w₁ w₂ : Fin d → ℝ}
    (hp : p₁ = p₂) (hc : c₁ = c₂) (hw : w₁ = w₂)
    (tr : EnsembleTransition p₁ c₁ w₁) :
    avgL (transCast hp hc hw tr) = avgL tr := by
  cases hp
  cases hc
  cases hw
  rfl

/-- Iterated application of `finite_ensemble_step` constructing a chain of ensemble transitions. -/
lemma build_ensemble_chain {d : ℕ} (P : ProfileData) (δ : ℝ) :
    ∀ (k : ℕ) (w : Fin k → Fin d → ℝ) (D₀ : DensityEnsemble d),
      (∀ j : Fin k, SatisfiesInvariant P δ D₀ (w j)) →
      ∃ (E : Fin (k + 1) → Ensemble d)
        (tr : ∀ j : Fin k, EnsembleTransition (E j.castSucc) (E j.succ) (w j)),
        E 0 = D₀.toEnsemble ∧ (∀ j, δ < avgT (tr j)) ∧ (∀ j, avgL (tr j) - avgT (tr j) < δ) := by
  intro k
  induction k with
  | zero =>
    intro w D₀ _
    exact ⟨fun _ => D₀.toEnsemble, fun j => Fin.elim0 j, rfl,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro w D₀ hinv
    obtain ⟨D₁, tr₀, hT₀, hLT₀, hinv₁⟩ :=
      finite_ensemble_step P δ D₀ (w 0) (hinv 0) (Fin.tail w) (fun r => hinv r.succ)
    obtain ⟨E', tr', hE'0, hT', hLT'⟩ := ih (Fin.tail w) D₁ hinv₁
    let E : Fin (k + 1 + 1) → Ensemble d := Fin.cons D₀.toEnsemble E'
    let tr_zero :
        EnsembleTransition (E (0 : Fin (k + 1)).castSucc) (E (0 : Fin (k + 1)).succ) (w 0) :=
      transCast
        (by dsimp only [E]; rw [Fin.castSucc_zero, Fin.cons_zero])
        (by dsimp only [E]; rw [Fin.cons_succ, hE'0])
        rfl tr₀
    let tr_succ : ∀ r : Fin k,
        EnsembleTransition (E r.succ.castSucc) (E r.succ.succ) (w r.succ) :=
      fun r => transCast
        (by dsimp only [E]; rw [Fin.castSucc_succ, Fin.cons_succ])
        (by dsimp only [E]; rw [Fin.cons_succ])
        (show Fin.tail w r = w r.succ from rfl) (tr' r)
    let tr : ∀ j : Fin (k + 1), EnsembleTransition (E j.castSucc) (E j.succ) (w j) :=
      Fin.cases tr_zero tr_succ
    refine ⟨E, tr, ?_, ?_, ?_⟩
    · dsimp only [E]
      rw [Fin.cons_zero]
    · intro j
      refine Fin.cases ?_ ?_ j
      · dsimp only [tr]
        rw [Fin.cases_zero]
        dsimp only [tr_zero]
        rw [avgT_transCast]
        exact hT₀
      · intro r
        dsimp only [tr]
        rw [Fin.cases_succ]
        dsimp only [tr_succ]
        rw [avgT_transCast]
        exact hT' r
    · intro j
      refine Fin.cases ?_ ?_ j
      · dsimp only [tr]
        rw [Fin.cases_zero]
        dsimp only [tr_zero]
        rw [avgL_transCast, avgT_transCast]
        exact hLT₀
      · intro r
        dsimp only [tr]
        rw [Fin.cases_succ]
        dsimp only [tr_succ]
        rw [avgL_transCast, avgT_transCast]
        exact hLT' r

/-- Universal Komlós theorem conditional on a certified `ProfileData` satisfying the tangent
inequalities and strict `δ` recovery margins. -/
theorem komlos_of_certified_profile (P : ProfileData) (δ : ℝ) (hδ_pos : 0 < δ)
    (htangA : ∀ s : ℝ, 0 ≤ s → JFun (bAVal P) s ≤ JFun (bAVal P) 1 + (s - 1) * JDeriv (bAVal P) 1)
    (htangB : ∀ s : ℝ, 0 ≤ s → JFun (bBVal P) s ≤ JFun (bBVal P) 1 + (s - 1) * JDeriv (bBVal P) 1)
    (hA_margin : δ < AVal P)
    (hBA_margin : BVal P - AVal P < δ)
    (hC_margin : Real.pi / komlosConstant < δ)
    {d n : ℕ} (A : Fin d → Fin n → ℝ) (K : ℝ) (hK : 0 < K)
    (hcol : ∀ j, colSq A j ≤ K ^ 2) :
    ∃ ε : Fin n → Bool, ∀ i, |signedSum A ε i| < komlosConstant * K := by
  refine komlos_reduction ?_ A K hK hcol
  intro d n _ _ w hw
  have hinv : ∀ j : Fin n, SatisfiesInvariant P δ (initCosineEnsemble d) (w j) := by
    intro j
    have hwj : eucSq (w j) ≤ 1 := hw j
    have hF := potentialF_prodCosine_ge_AVal P htangA hwj
    have hG := potentialG_prodCosine_le_BVal P htangB hwj
    unfold SatisfiesInvariant initCosineEnsemble
    dsimp only
    rw [Fintype.sum_unique, Fintype.sum_unique, one_mul, one_mul]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨E, tr, hE0, hT, hLT⟩ := build_ensemble_chain P δ n w (initCosineEnsemble d) hinv
  rw [initCosineEnsemble_toEnsemble d] at hE0
  obtain ⟨ε, hε⟩ := recovery_induction hδ_pos w E hE0 tr hT hLT
  have hC_lt : Real.pi / δ < komlosConstant := by
    rw [div_lt_iff₀ hδ_pos, mul_comm]
    exact (div_lt_iff₀ komlosConstant_pos).mp hC_margin
  exact ⟨ε, fun i => lt_of_le_of_lt (hε i) hC_lt⟩

end KomlosConjecture.Assembly.MatrixTheorem

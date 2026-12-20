import Main.Foundation.Basic
import Main.Foundation.InnerProduct
import Main.Recovery.SupportFunctional
import Main.Recovery.Ensemble
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Recovery.CommonSign

open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Recovery.SupportFunctional
open KomlosConjecture.Recovery.Ensemble

private lemma sum_apply_finset {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, Pi.zero_apply]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Pi.add_apply, ih]

private def transCastParent {d : ℕ} {p₁ p₂ child : Ensemble d} {w : Fin d → ℝ}
    (h : p₁ = p₂) (tr : EnsembleTransition p₁ child w) :
    EnsembleTransition p₂ child w :=
  h ▸ tr

private lemma avgT_transCastParent {d : ℕ} {p₁ p₂ child : Ensemble d} {w : Fin d → ℝ}
    (h : p₁ = p₂) (tr : EnsembleTransition p₁ child w) :
    avgT (transCastParent h tr) = avgT tr := by
  cases h
  rfl

private lemma avgL_transCastParent {d : ℕ} {p₁ p₂ child : Ensemble d} {w : Fin d → ℝ}
    (h : p₁ = p₂) (tr : EnsembleTransition p₁ child w) :
    avgL (transCastParent h tr) = avgL tr := by
  cases h
  rfl

private lemma signR_true : signR true = 1 := by
  rw [signR]
  exact ite_eq_left rfl

private lemma signR_false : signR false = -1 := by
  rw [signR]
  exact ite_eq_right (by intro h; cases h)

/-- Lemma 7.1: one-column common-sign recovery step between parent and child ensembles. -/
lemma common_sign_step {d : ℕ} {parent child : Ensemble d} {w : Fin d → ℝ}
    (tr : EnsembleTransition parent child w) {δ : ℝ} (hδ : 0 < δ)
    (hT : δ < avgT tr) (hLT : avgL tr - avgT tr < δ)
    {y : Fin d → ℝ} (hy : y ∈ feasibleBody (avgSupportFun child)) :
    y + δ • w ∈ feasibleBody (avgSupportFun parent) ∨
      y - δ • w ∈ feasibleBody (avgSupportFun parent) := by
  by_contra h
  have h1 : ¬ ∀ θ, eucDot θ (y + δ • w) ≤ avgSupportFun parent θ :=
    fun hmem => h (Or.inl hmem)
  have h2 : ¬ ∀ φ, eucDot φ (y - δ • w) ≤ avgSupportFun parent φ :=
    fun hmem => h (Or.inr hmem)
  obtain ⟨θ₀, hθ₀_not⟩ := Classical.not_forall.mp h1
  obtain ⟨φ₀, hφ₀_not⟩ := Classical.not_forall.mp h2
  have hθ₀ : avgSupportFun parent θ₀ < eucDot θ₀ (y + δ • w) := lt_of_not_ge hθ₀_not
  have hφ₀ : avgSupportFun parent φ₀ < eucDot φ₀ (y - δ • w) := lt_of_not_ge hφ₀_not
  let a : ℝ := eucDot θ₀ w
  let b : ℝ := eucDot φ₀ w
  have ha_pos : 0 < a := by
    by_contra ha_le
    have ha : a ≤ 0 := le_of_not_gt ha_le
    have habs : |a| = -a := abs_of_nonpos ha
    have hyθ₀ : eucDot θ₀ y ≤ avgSupportFun child θ₀ := hy θ₀
    have htrθ₀ : avgSupportFun child θ₀ ≤
        avgSupportFun parent θ₀ + |a| * (avgL tr - avgT tr) :=
      avgSupportFun_le_of_transition tr θ₀
    have hdot : eucDot θ₀ (y + δ • w) = eucDot θ₀ y + δ * a := by
      rw [eucDot_add_right, eucDot_smul_right]
    have hneg_prod : |a| * (avgL tr - avgT tr - δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg a) (by linarith)
    have hcalc : eucDot θ₀ (y + δ • w) ≤ avgSupportFun parent θ₀ := by
      calc
        eucDot θ₀ (y + δ • w) = eucDot θ₀ y + δ * a := hdot
        _ = eucDot θ₀ y - δ * |a| := by rw [habs]; ring
        _ ≤ avgSupportFun parent θ₀ + |a| * (avgL tr - avgT tr) - δ * |a| := by linarith
        _ = avgSupportFun parent θ₀ + |a| * (avgL tr - avgT tr - δ) := by ring
        _ ≤ avgSupportFun parent θ₀ := by linarith
    linarith
  have hb_neg : b < 0 := by
    by_contra hb_ge
    have hb : 0 ≤ b := le_of_not_gt hb_ge
    have habs : |b| = b := abs_of_nonneg hb
    have hyφ₀ : eucDot φ₀ y ≤ avgSupportFun child φ₀ := hy φ₀
    have htrφ₀ : avgSupportFun child φ₀ ≤
        avgSupportFun parent φ₀ + |b| * (avgL tr - avgT tr) :=
      avgSupportFun_le_of_transition tr φ₀
    have hdot : eucDot φ₀ (y - δ • w) = eucDot φ₀ y - δ * b := by
      rw [eucDot_sub_right, eucDot_smul_right]
    have hneg_prod : |b| * (avgL tr - avgT tr - δ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg b) (by linarith)
    have hcalc : eucDot φ₀ (y - δ • w) ≤ avgSupportFun parent φ₀ := by
      calc
        eucDot φ₀ (y - δ • w) = eucDot φ₀ y - δ * b := hdot
        _ = eucDot φ₀ y - δ * |b| := by rw [habs]
        _ ≤ avgSupportFun parent φ₀ + |b| * (avgL tr - avgT tr) - δ * |b| := by linarith
        _ = avgSupportFun parent φ₀ + |b| * (avgL tr - avgT tr - δ) := by ring
        _ ≤ avgSupportFun parent φ₀ := by linarith
    linarith
  have hnb_pos : 0 < -b := neg_pos.mpr hb_neg
  let θ : Fin d → ℝ := a⁻¹ • θ₀
  let φ : Fin d → ℝ := (-b)⁻¹ • φ₀
  have hθ : eucDot θ w = 1 := by
    dsimp only [θ]
    rw [eucDot_smul_left]
    exact inv_mul_cancel₀ ha_pos.ne'
  have hφ : eucDot φ w = -1 := by
    dsimp only [φ]
    rw [eucDot_smul_left]
    have hmul : (-b)⁻¹ * b = -((-b)⁻¹ * (-b)) := by ring
    rw [hmul, inv_mul_cancel₀ hnb_pos.ne']
  have hθ_lt : avgSupportFun parent θ < eucDot θ y + δ := by
    have hainv_pos : 0 < a⁻¹ := inv_pos.mpr ha_pos
    have hmul := mul_lt_mul_of_pos_left hθ₀ hainv_pos
    have hsmul : avgSupportFun parent θ = a⁻¹ * avgSupportFun parent θ₀ :=
      avgSupportFun_smul_nonneg parent hainv_pos.le θ₀
    have hdot : a⁻¹ * eucDot θ₀ (y + δ • w) = eucDot θ y + δ := by
      rw [← eucDot_smul_left]
      change eucDot θ (y + δ • w) = eucDot θ y + δ
      rw [eucDot_add_right, eucDot_smul_right, hθ, mul_one]
    rw [← hsmul, hdot] at hmul
    exact hmul
  have hφ_lt : avgSupportFun parent φ < eucDot φ y + δ := by
    have hnbinv_pos : 0 < (-b)⁻¹ := inv_pos.mpr hnb_pos
    have hmul := mul_lt_mul_of_pos_left hφ₀ hnbinv_pos
    have hsmul : avgSupportFun parent φ = (-b)⁻¹ * avgSupportFun parent φ₀ :=
      avgSupportFun_smul_nonneg parent hnbinv_pos.le φ₀
    have hdot : (-b)⁻¹ * eucDot φ₀ (y - δ • w) = eucDot φ y + δ := by
      rw [← eucDot_smul_left]
      change eucDot φ (y - δ • w) = eucDot φ y + δ
      rw [eucDot_sub_right, eucDot_smul_right, hφ]
      ring
    rw [← hsmul, hdot] at hmul
    exact hmul
  have h_upper : eucDot θ y + eucDot φ y ≤
      avgSupportFun parent θ + avgSupportFun parent φ - 2 * avgT tr := by
    have hle := (hy (θ + φ)).trans (avgSupportFun_add_le_of_transition tr hθ hφ)
    rwa [eucDot_add_left] at hle
  have h_lt : avgT tr < δ := by linarith
  exact lt_asymm (mul_lt_mul_of_pos_left hT hδ) (mul_lt_mul_of_pos_left h_lt hδ)

/-- Section 8: finite backward induction along an ensemble transition chain. -/
lemma recovery_induction_gen {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∀ (n : ℕ) (w : Fin n → Fin d → ℝ) (E : Fin (n + 1) → Ensemble d)
      (tr : ∀ j : Fin n, EnsembleTransition (E j.castSucc) (E j.succ) (w j)),
      (∀ j, δ < avgT (tr j)) → (∀ j, avgL (tr j) - avgT (tr j) < δ) →
      ∀ {y_end : Fin d → ℝ}, y_end ∈ feasibleBody (avgSupportFun (E (Fin.last n))) →
      ∃ ε : Fin n → Bool,
        (y_end + δ • ∑ j : Fin n, signR (ε j) • w j) ∈ feasibleBody (avgSupportFun (E 0)) := by
  intro n
  induction n with
  | zero =>
    intro w E _ _ _ y_end hy_end
    refine ⟨Fin.elim0, ?_⟩
    have hzero : y_end + δ • ∑ j : Fin 0, signR (Fin.elim0 j) • w j = y_end := by
      funext i
      simp only [Fin.sum_univ_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, mul_zero, add_zero]
    rw [hzero]
    rw [Fin.last_zero] at hy_end
    exact hy_end
  | succ n ih =>
    intro w E tr hT hLT y_end hy_end
    let w' : Fin n → Fin d → ℝ := fun j => w j.succ
    let E' : Fin (n + 1) → Ensemble d := fun k => E k.succ
    let tr' : ∀ j : Fin n, EnsembleTransition (E' j.castSucc) (E' j.succ) (w' j) :=
      fun j => transCastParent (congrArg E (Fin.castSucc_succ j)) (tr j.succ)
    have hT' : ∀ j : Fin n, δ < avgT (tr' j) := by
      intro j
      dsimp only [tr']
      rw [avgT_transCastParent]
      exact hT j.succ
    have hLT' : ∀ j : Fin n, avgL (tr' j) - avgT (tr' j) < δ := by
      intro j
      dsimp only [tr']
      rw [avgL_transCastParent, avgT_transCastParent]
      exact hLT j.succ
    have hy_end' : y_end ∈ feasibleBody (avgSupportFun (E' (Fin.last n))) := by
      dsimp only [E']
      rw [Fin.succ_last]
      exact hy_end
    obtain ⟨ε', hε'⟩ := ih w' E' tr' hT' hLT' hy_end'
    let y₁ : Fin d → ℝ := y_end + δ • ∑ j : Fin n, signR (ε' j) • w' j
    have hy₁ : y₁ ∈ feasibleBody (avgSupportFun (E (0 : Fin (n + 1)).succ)) := hε'
    have hstep := common_sign_step (tr 0) hδ (hT 0) (hLT 0) hy₁
    rw [Fin.castSucc_zero] at hstep
    rcases hstep with hplus | hminus
    · let ε : Fin (n + 1) → Bool := Fin.cons true ε'
      refine ⟨ε, ?_⟩
      have heq :
          y_end + δ • ∑ j : Fin (n + 1), signR (ε j) • w j =
            y₁ + δ • w 0 := by
        rw [Fin.sum_univ_succ]
        dsimp only [ε, y₁, w']
        funext i
        simp only [Fin.cons_zero, Fin.cons_succ, signR_true,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_apply_finset]
        ring
      rw [heq]
      exact hplus
    · let ε : Fin (n + 1) → Bool := Fin.cons false ε'
      refine ⟨ε, ?_⟩
      have heq :
          y_end + δ • ∑ j : Fin (n + 1), signR (ε j) • w j =
            y₁ - δ • w 0 := by
        rw [Fin.sum_univ_succ]
        dsimp only [ε, y₁, w']
        funext i
        simp only [Fin.cons_zero, Fin.cons_succ, signR_false,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_apply_finset]
        ring
      rw [heq]
      exact hminus

/-- Section 8: global common-sign recovery yielding an `ℓ∞` discrepancy bound `≤ π / δ`. -/
theorem recovery_induction {d n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (w : Fin n → Fin d → ℝ) (E : Fin (n + 1) → Ensemble d)
    (hE0 : E 0 = singletonCubeEnsemble d)
    (tr : ∀ j : Fin n, EnsembleTransition (E j.castSucc) (E j.succ) (w j))
    (hT : ∀ j, δ < avgT (tr j)) (hLT : ∀ j, avgL (tr j) - avgT (tr j) < δ) :
    ∃ ε : Fin n → Bool, ∀ i : Fin d, |∑ j : Fin n, signR (ε j) * w j i| ≤ Real.pi / δ := by
  obtain ⟨ε, hε⟩ :=
    recovery_induction_gen hδ n w E tr hT hLT (zero_mem_feasibleBody (E (Fin.last n)))
  rw [zero_add, hE0] at hε
  refine ⟨ε, fun i => ?_⟩
  have habs : |(δ • ∑ j : Fin n, signR (ε j) • w j) i| ≤ Real.pi :=
    piCube_feasible_abs_le hε i
  have hcoord :
      (δ • ∑ j : Fin n, signR (ε j) • w j) i = δ * ∑ j : Fin n, signR (ε j) * w j i := by
    rw [Pi.smul_apply, smul_eq_mul, sum_apply_finset]
    congr 1
  rw [hcoord, abs_mul, abs_of_pos hδ, mul_comm δ] at habs
  exact (le_div_iff₀ hδ).mpr habs

end KomlosConjecture.Recovery.CommonSign

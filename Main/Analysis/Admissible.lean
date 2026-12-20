import Main.Analysis.LogConcave
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace KomlosConjecture.Analysis.Admissible

open MeasureTheory
open KomlosConjecture.Analysis.LogConcave

set_option linter.dupNamespace false in
structure Admissible {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop where
  continuous : Continuous f
  hasCompactSupport : HasCompactSupport f
  logConcave : LogConcave f

noncomputable def mass {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ y : Fin d → ℝ, f y

def suppBody {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Set (Fin d → ℝ) :=
  tsupport f

def EvenFun {d : ℕ} (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ y, f (-y) = f y

lemma admissible_nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    0 ≤ f y :=
  hf.logConcave.1 y

lemma admissible_integrable {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport

lemma admissible_zero (d : ℕ) : Admissible (fun _ : Fin d → ℝ => (0 : ℝ)) where
  continuous := continuous_const
  hasCompactSupport := HasCompactSupport.zero
  logConcave := logConcave_zero

lemma admissible_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Admissible (fun y => c * f y) where
  continuous := continuous_const.mul hf.continuous
  hasCompactSupport := hf.hasCompactSupport.comp_left (g := fun x => c * x) (mul_zero c)
  logConcave := logConcave_smul hc hf.logConcave

lemma admissible_translate {d : ℕ} (v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Admissible (fun y => f (y + v)) where
  continuous := hf.continuous.comp (continuous_id.add continuous_const)
  hasCompactSupport := by
    simpa only [Function.comp_def, Homeomorph.coe_addRight] using
      hf.hasCompactSupport.comp_homeomorph (Homeomorph.addRight v)
  logConcave := logConcave_comp_add v hf.logConcave

lemma mass_nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : 0 ≤ mass f :=
  integral_nonneg (admissible_nonneg hf)

lemma mass_smul {d : ℕ} (c : ℝ) (f : (Fin d → ℝ) → ℝ) :
    mass (fun y => c * f y) = c * mass f :=
  integral_const_mul c f

lemma mass_translate {d : ℕ} (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    mass (fun y => f (y + v)) = mass f :=
  integral_add_right_eq_self f v

lemma mass_pos_iff_ne_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    0 < mass f ↔ ∃ y, f y ≠ 0 := by
  constructor
  · intro hm
    by_contra h
    have hf0 : ∀ y, f y = 0 := fun y => by
      by_contra hy
      exact h ⟨y, hy⟩
    have hm0 : mass f = 0 := by
      simp only [mass, hf0, integral_zero]
    linarith
  · rintro ⟨y₀, hy₀⟩
    have hpos : 0 < f y₀ := lt_of_le_of_ne (admissible_nonneg hf y₀) hy₀.symm
    have hU_open : IsOpen {y : Fin d → ℝ | 0 < f y} :=
      isOpen_lt continuous_const hf.continuous
    have hU_nhds : {y : Fin d → ℝ | 0 < f y} ∈ nhds y₀ := hU_open.mem_nhds hpos
    rcases Metric.mem_nhds_iff.mp hU_nhds with ⟨r, hr, hball⟩
    have hball_pos : 0 < volume (Metric.ball y₀ r) := by
      rw [Real.volume_pi_ball y₀ hr]
      exact ENNReal.ofReal_pos.mpr (by positivity)
    have hball_sub : Metric.ball y₀ r ⊆ Function.support f := fun y hy =>
      ne_of_gt (hball hy)
    have hsupp_pos : 0 < volume (Function.support f) :=
      lt_of_lt_of_le hball_pos (measure_mono hball_sub)
    exact (integral_pos_iff_support_of_nonneg (admissible_nonneg hf)
      (admissible_integrable hf)).mpr hsupp_pos

lemma eq_zero_of_admissible_mass_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f)
    (hm : mass f = 0) : ∀ y, f y = 0 := by
  intro y
  by_contra hy
  have hpos : 0 < mass f := (mass_pos_iff_ne_zero hf).mpr ⟨y, hy⟩
  linarith

lemma suppBody_eq_closure_pos {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    suppBody f = closure {y | 0 < f y} := by
  have hsupp : Function.support f = {y | 0 < f y} := by
    ext y
    exact ⟨fun hy => lt_of_le_of_ne (admissible_nonneg hf y) (Ne.symm hy),
      fun hy => ne_of_gt hy⟩
  rw [suppBody, tsupport, hsupp]

lemma suppBody_nonempty {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (hm : 0 < mass f) :
    (suppBody f).Nonempty := by
  obtain ⟨y, hy⟩ := (mass_pos_iff_ne_zero hf).mp hm
  exact ⟨y, subset_tsupport f hy⟩

lemma suppBody_isCompact {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    IsCompact (suppBody f) :=
  hf.hasCompactSupport.isCompact

lemma suppBody_convex {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Convex ℝ (suppBody f) := by
  rw [suppBody_eq_closure_pos hf]
  exact (logConcave_convex_pos hf.logConcave).closure

lemma suppBody_symm {d : ℕ} {f : (Fin d → ℝ) → ℝ} (heven : EvenFun f) :
    ∀ y ∈ suppBody f, -y ∈ suppBody f := by
  have hsub : Function.support f ⊆ Neg.neg ⁻¹' tsupport f := by
    intro x hx
    have hneg : f (-x) ≠ 0 := by
      rw [heven x]
      exact hx
    exact subset_tsupport f hneg
  have hclosed : IsClosed (Neg.neg ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage continuous_neg
  intro y hy
  exact closure_minimal hsub hclosed hy

lemma suppBody_smul_pos {d : ℕ} {c : ℝ} (hc : 0 < c) (f : (Fin d → ℝ) → ℝ) :
    suppBody (fun y => c * f y) = suppBody f := by
  have hsupp : Function.support (fun y => c * f y) = Function.support f := by
    ext y
    constructor
    · intro hy hfy
      exact hy (show c * f y = 0 by rw [hfy, mul_zero])
    · intro hy hmul
      rcases mul_eq_zero.mp hmul with hc0 | hfy
      · exact hc.ne' hc0
      · exact hy hfy
  rw [suppBody, suppBody, tsupport, tsupport, hsupp]

lemma admissible_of_tendstoUniformly {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hg : ∀ i, Admissible (g i)) (hsupp : ∀ i, ∀ y ∉ K, g i y = 0)
    (hunif : TendstoUniformly g f l) : Admissible f ∧ ∀ y ∉ K, f y = 0 := by
  have hf_supp : ∀ y ∉ K, f y = 0 := by
    intro y hy
    have hlim : Filter.Tendsto (fun i => g i y) l (nhds (f y)) := hunif.tendsto_at y
    have hzero : Filter.Tendsto (fun i => g i y) l (nhds (0 : ℝ)) := by
      have heq : (fun i => g i y) = fun _ => (0 : ℝ) := funext fun i => hsupp i y hy
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hzero
  have hf_cont : Continuous f :=
    hunif.continuous (Filter.Eventually.of_forall fun i => (hg i).continuous).frequently
  have hf_compact : HasCompactSupport f := HasCompactSupport.intro hK hf_supp
  have hf_lc : LogConcave f :=
    logConcave_tendsto (fun i => (hg i).logConcave) (fun y => hunif.tendsto_at y)
  exact ⟨⟨hf_cont, hf_compact, hf_lc⟩, hf_supp⟩

lemma mass_tendsto_of_tendstoUniformly {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hg_cont : ∀ i, Continuous (g i)) (hf_cont : Continuous f)
    (hsupp : ∀ i, ∀ y ∉ K, g i y = 0) (hf_supp : ∀ y ∉ K, f y = 0)
    (hunif : TendstoUniformly g f l) :
    Filter.Tendsto (fun i => mass (g i)) l (nhds (mass f)) := by
  have hg_int : ∀ i, Integrable (g i) := fun i =>
    (hg_cont i).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hsupp i))
  have hf_int : Integrable f :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK hf_supp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK_nonneg : 0 ≤ volume.real K := measureReal_nonneg
  have hden_pos : 0 < volume.real K + 1 := by linarith
  let δ : ℝ := ε / (volume.real K + 1)
  have hδ : 0 < δ := div_pos hε hden_pos
  filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) δ hδ] with i hi
  have hmass_eq : mass (g i) - mass f = ∫ y in K, (g i y - f y) := by
    calc
      mass (g i) - mass f
        = (∫ y, g i y) - ∫ y, f y := rfl
      _ = ∫ y, (g i y - f y) := (integral_sub (hg_int i) hf_int).symm
      _ = ∫ y in K, (g i y - f y) := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
            rw [hsupp i y hy, hf_supp y hy, sub_zero]
  have h_le : ∀ y, ‖g i y - f y‖ ≤ δ := fun y => by
    rw [← dist_eq_norm, dist_comm]
    exact (hi y).le
  have h_bound : ‖∫ y in K, (g i y - f y)‖ ≤ δ * volume.real K := by
    calc
      ‖∫ y in K, (g i y - f y)‖
        ≤ ∫ y in K, δ :=
            norm_integral_le_of_norm_le (continuousOn_const.integrableOn_compact hK)
              (Filter.Eventually.of_forall h_le)
      _ = δ * volume.real K := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hlt : δ * volume.real K < ε := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos, mul_add, mul_one]
    linarith
  rw [dist_eq_norm, hmass_eq]
  exact lt_of_le_of_lt h_bound hlt

end KomlosConjecture.Analysis.Admissible

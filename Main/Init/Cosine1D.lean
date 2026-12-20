import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.Cosine1D

open MeasureTheory
open scoped intervalIntegral

noncomputable def p1 (t : ℝ) : ℝ :=
  if |t| ≤ Real.pi then (Real.cos (t / 2)) ^ 2 / Real.pi else 0

noncomputable def p1' (t : ℝ) : ℝ :=
  if |t| ≤ Real.pi then -(Real.cos (t / 2) * Real.sin (t / 2)) / Real.pi else 0

lemma p1_nonneg (t : ℝ) : 0 ≤ p1 t := by
  unfold p1
  split_ifs
  · exact div_nonneg (sq_nonneg _) Real.pi_pos.le
  · exact le_rfl

lemma p1_even (t : ℝ) : p1 (-t) = p1 t := by
  simp only [p1, abs_neg, neg_div, Real.cos_neg]

lemma p1_eq_zero_of_pi_le {t : ℝ} (ht : Real.pi ≤ |t|) : p1 t = 0 := by
  unfold p1
  rcases lt_or_eq_of_le ht with h | h
  · simp [not_le_of_gt h]
  · have hcos : Real.cos (t / 2) = 0 := by
      rcases (abs_eq Real.pi_pos.le).mp h.symm with rfl | rfl
      · exact Real.cos_pi_div_two
      · rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [hcos]

private lemma p1'_eq_zero_of_pi_le {t : ℝ} (ht : Real.pi ≤ |t|) : p1' t = 0 := by
  unfold p1'
  rcases lt_or_eq_of_le ht with h | h
  · simp [not_le_of_gt h]
  · have hcos : Real.cos (t / 2) = 0 := by
      rcases (abs_eq Real.pi_pos.le).mp h.symm with rfl | rfl
      · exact Real.cos_pi_div_two
      · rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [hcos]

lemma p1_pos_iff {t : ℝ} : 0 < p1 t ↔ |t| < Real.pi := by
  constructor
  · intro h
    by_contra hge
    rw [not_lt] at hge
    rw [p1_eq_zero_of_pi_le hge] at h
    exact lt_irrefl 0 h
  · intro ht
    have hmem : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rcases abs_lt.mp ht with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hcos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo hmem
    unfold p1
    split_ifs with hle
    · exact div_pos (sq_pos_of_pos hcos) Real.pi_pos
    · exact absurd ht.le hle

lemma support_p1_subset : Function.support p1 ⊆ Set.Icc (-Real.pi) Real.pi := by
  intro t ht
  have hlt : |t| < Real.pi := by
    by_contra hge
    exact ht (p1_eq_zero_of_pi_le (not_lt.mp hge))
  exact abs_le.mp hlt.le

lemma p1_tsupport_subset : tsupport p1 ⊆ Set.Icc (-Real.pi) Real.pi :=
  closure_minimal support_p1_subset isClosed_Icc

lemma p1_hasCompactSupport : HasCompactSupport p1 :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_p1_subset

private lemma p1Body_hasDerivAt (t : ℝ) :
    HasDerivAt (fun u : ℝ => (Real.cos (u / 2)) ^ 2 / Real.pi)
      (-(Real.cos (t / 2) * Real.sin (t / 2)) / Real.pi) t := by
  refine (((((hasDerivAt_id' t).div_const 2).cos).pow 2).div_const Real.pi).congr_deriv ?_
  norm_num
  ring

lemma p1_hasDerivAt (t : ℝ) : HasDerivAt p1 (p1' t) t := by
  rcases lt_trichotomy |t| Real.pi with hlt | heq | hgt
  · have hmem : t ∈ Set.Ioo (-Real.pi) Real.pi := abs_lt.mp hlt
    have hev : p1 =ᶠ[nhds t] fun u => (Real.cos (u / 2)) ^ 2 / Real.pi := by
      change ∀ᶠ u in nhds t, p1 u = (Real.cos (u / 2)) ^ 2 / Real.pi
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with u hu
      unfold p1
      split_ifs with hle
      · rfl
      · exact absurd (abs_lt.mpr hu).le hle
    have hp1' : p1' t = -(Real.cos (t / 2) * Real.sin (t / 2)) / Real.pi := by
      unfold p1'
      split_ifs with hle
      · rfl
      · exact absurd hlt.le hle
    rw [hp1']
    exact (p1Body_hasDerivAt t).congr_of_eventuallyEq hev
  · rw [p1'_eq_zero_of_pi_le heq.symm.le]
    rcases (abs_eq Real.pi_pos.le).mp heq with rfl | rfl
    · have hleft : HasDerivWithinAt p1 0 (Set.Iic Real.pi) Real.pi := by
        have hbody : HasDerivWithinAt (fun u : ℝ => (Real.cos (u / 2)) ^ 2 / Real.pi) 0
            (Set.Iic Real.pi ∩ Set.Ioi (-Real.pi)) Real.pi := by
          have hb : HasDerivAt (fun u : ℝ => (Real.cos (u / 2)) ^ 2 / Real.pi) 0 Real.pi := by
            simpa [Real.cos_pi_div_two] using p1Body_hasDerivAt Real.pi
          exact hb.hasDerivWithinAt
        have hcongr : HasDerivWithinAt p1 0 (Set.Iic Real.pi ∩ Set.Ioi (-Real.pi)) Real.pi := by
          refine hbody.congr ?_ ?_
          · intro u hu
            unfold p1
            split_ifs with hle
            · rfl
            · exact absurd (abs_le.mpr ⟨hu.2.le, hu.1⟩) hle
          · unfold p1
            split_ifs with hle
            · rfl
            · exact absurd (abs_le.mpr ⟨by linarith [Real.pi_pos], le_rfl⟩) hle
        exact (hasDerivWithinAt_inter
          (isOpen_Ioi.mem_nhds (by linarith [Real.pi_pos] : -Real.pi < Real.pi))).mp hcongr
      have hright : HasDerivWithinAt p1 0 (Set.Ici Real.pi) Real.pi := by
        refine (hasDerivWithinAt_const Real.pi (Set.Ici Real.pi) (0 : ℝ)).congr ?_ ?_
        · intro u hu
          exact p1_eq_zero_of_pi_le (le_trans hu (le_abs_self u))
        · exact p1_eq_zero_of_pi_le (abs_of_nonneg Real.pi_pos.le).ge
      have huni : Set.Iic Real.pi ∪ Set.Ici Real.pi = Set.univ := by
        ext x
        simp
      have hunion := hleft.union hright
      rwa [huni, hasDerivWithinAt_univ] at hunion
    · have hleft : HasDerivWithinAt p1 0 (Set.Iic (-Real.pi)) (-Real.pi) := by
        refine (hasDerivWithinAt_const (-Real.pi) (Set.Iic (-Real.pi)) (0 : ℝ)).congr ?_ ?_
        · intro u hu
          exact p1_eq_zero_of_pi_le (by linarith [neg_le_abs u, show u ≤ -Real.pi from hu])
        · exact p1_eq_zero_of_pi_le (by rw [abs_neg, abs_of_nonneg Real.pi_pos.le])
      have hright : HasDerivWithinAt p1 0 (Set.Ici (-Real.pi)) (-Real.pi) := by
        have hbody : HasDerivWithinAt (fun u : ℝ => (Real.cos (u / 2)) ^ 2 / Real.pi) 0
            (Set.Ici (-Real.pi) ∩ Set.Iio Real.pi) (-Real.pi) := by
          have hb : HasDerivAt (fun u : ℝ => (Real.cos (u / 2)) ^ 2 / Real.pi) 0 (-Real.pi) := by
            simpa [neg_div, Real.cos_neg, Real.cos_pi_div_two] using p1Body_hasDerivAt (-Real.pi)
          exact hb.hasDerivWithinAt
        have hcongr : HasDerivWithinAt p1 0 (Set.Ici (-Real.pi) ∩ Set.Iio Real.pi) (-Real.pi) := by
          refine hbody.congr ?_ ?_
          · intro u hu
            unfold p1
            split_ifs with hle
            · rfl
            · exact absurd (abs_le.mpr ⟨hu.1, hu.2.le⟩) hle
          · unfold p1
            split_ifs with hle
            · rfl
            · exact absurd (abs_le.mpr ⟨le_rfl, by linarith [Real.pi_pos]⟩) hle
        exact (hasDerivWithinAt_inter
          (isOpen_Iio.mem_nhds (by linarith [Real.pi_pos] : -Real.pi < Real.pi))).mp hcongr
      have huni : Set.Iic (-Real.pi) ∪ Set.Ici (-Real.pi) = Set.univ := by
        ext x
        simp
      have hunion := hleft.union hright
      rwa [huni, hasDerivWithinAt_univ] at hunion
  · have hopen : IsOpen (abs ⁻¹' Set.Ioi Real.pi) := isOpen_Ioi.preimage continuous_abs
    have hev : p1 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      change ∀ᶠ u in nhds t, p1 u = 0
      filter_upwards [hopen.mem_nhds hgt] with u hu
      exact p1_eq_zero_of_pi_le (le_of_lt hu)
    have hp1' : p1' t = 0 := p1'_eq_zero_of_pi_le hgt.le
    rw [hp1']
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

lemma p1'_continuous : Continuous p1' := by
  rw [show p1' = fun t : ℝ =>
      if |t| ≤ Real.pi then -(Real.cos (t / 2) * Real.sin (t / 2)) / Real.pi else 0 from rfl]
  refine continuous_if_le continuous_abs continuous_const ?_ continuousOn_const ?_
  · refine Continuous.continuousOn ?_
    exact (((Real.continuous_cos.comp (continuous_id.div_const 2)).mul
      (Real.continuous_sin.comp (continuous_id.div_const 2))).neg).div_const Real.pi
  · intro t ht
    have hcos : Real.cos (t / 2) = 0 := by
      rcases (abs_eq Real.pi_pos.le).mp ht with rfl | rfl
      · exact Real.cos_pi_div_two
      · rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [hcos]

lemma p1_continuous : Continuous p1 :=
  continuous_iff_continuousAt.mpr fun t => (p1_hasDerivAt t).continuousAt

lemma p1_integrable : Integrable p1 :=
  p1_continuous.integrable_of_hasCompactSupport p1_hasCompactSupport

lemma p1_deriv_eq_tan {t : ℝ} (ht : |t| < Real.pi) : p1' t = -Real.tan (t / 2) * p1 t := by
  have hmem : t / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rcases abs_lt.mp ht with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hcos_ne : Real.cos (t / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hmem).ne'
  unfold p1' p1
  split_ifs with hle
  · rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_ne, Real.pi_ne_zero]
  · exact absurd ht.le hle

lemma p1_integral_eq_one : ∫ t : ℝ, p1 t = 1 := by
  have hzero : ∀ t, t ∉ Set.Ioc (-Real.pi) Real.pi → p1 t = 0 := by
    intro t ht
    apply p1_eq_zero_of_pi_le
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    rcases ht with h | h
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  have hset : ∫ t in Set.Ioc (-Real.pi) Real.pi, p1 t = ∫ t : ℝ, p1 t :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero
  rw [← hset]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hcongr : Set.EqOn p1 (fun t : ℝ => (Real.cos (t / 2)) ^ 2 / Real.pi)
      (Set.uIcc (-Real.pi) Real.pi) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at ht
    unfold p1
    split_ifs with hle
    · rfl
    · exact absurd (abs_le.mpr ht) hle
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun u : ℝ => (u + Real.sin u) / (2 * Real.pi))
        ((Real.cos (t / 2)) ^ 2 / Real.pi) t := by
    intro t _
    refine (((hasDerivAt_id' t).add (Real.hasDerivAt_sin t)).div_const (2 * Real.pi)).congr_deriv ?_
    have hcos : Real.cos t = 2 * (Real.cos (t / 2)) ^ 2 - 1 := by
      have h2 := Real.cos_two_mul (t / 2)
      rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    rw [hcos]
    field_simp [Real.pi_ne_zero]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (Real.cos (t / 2)) ^ 2 / Real.pi)
      volume (-Real.pi) Real.pi :=
    (((Real.continuous_cos.comp (continuous_id.div_const 2)).pow 2).div_const
      Real.pi).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_pi, Real.sin_neg, neg_zero, add_zero]
  field_simp [Real.pi_ne_zero]
  ring

lemma p1_logConcave :
    ∀ x y t : ℝ, 0 < t → t < 1 →
      p1 ((1 - t) * x + t * y) ≥ (p1 x) ^ (1 - t) * (p1 y) ^ t := by
  intro x y t ht0 ht1
  by_cases hx : |x| < Real.pi
  · by_cases hy : |y| < Real.pi
    · have hx_mem : x ∈ Set.Ioo (-Real.pi) Real.pi := abs_lt.mp hx
      have hy_mem : y ∈ Set.Ioo (-Real.pi) Real.pi := abs_lt.mp hy
      have h1t : 0 < 1 - t := by linarith
      let z : ℝ := (1 - t) * x + t * y
      have hz_mem : z ∈ Set.Ioo (-Real.pi) Real.pi :=
        ⟨by nlinarith [hx_mem.1, hy_mem.1, ht0, h1t],
         by nlinarith [hx_mem.2, hy_mem.2, ht0, h1t]⟩
      have hz : |z| < Real.pi := abs_lt.mpr hz_mem
      let L : ℝ → ℝ := fun u => Real.log (p1 u)
      have hL_deriv : ∀ u ∈ Set.Ioo (-Real.pi) Real.pi,
          HasDerivAt L (-Real.tan (u / 2)) u := by
        intro u hu
        have hu_abs : |u| < Real.pi := abs_lt.mpr hu
        have hpos : 0 < p1 u := p1_pos_iff.mpr hu_abs
        have hlog := (p1_hasDerivAt u).log hpos.ne'
        convert hlog using 1
        rw [p1_deriv_eq_tan hu_abs, mul_div_cancel_right₀ _ hpos.ne']
      have hL_cont : ContinuousOn L (Set.Ioo (-Real.pi) Real.pi) :=
        fun u hu => (hL_deriv u hu).continuousAt.continuousWithinAt
      have hL_diff : DifferentiableOn ℝ L (interior (Set.Ioo (-Real.pi) Real.pi)) := by
        rw [interior_Ioo]
        exact fun u hu => (hL_deriv u hu).differentiableAt.differentiableWithinAt
      have hL_anti : AntitoneOn (deriv L) (interior (Set.Ioo (-Real.pi) Real.pi)) := by
        rw [interior_Ioo]
        intro u hu v hv huv
        rw [(hL_deriv u hu).deriv, (hL_deriv v hv).deriv, neg_le_neg_iff]
        have hu2 : u / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hv2 : v / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hv.1], by linarith [hv.2]⟩
        exact Real.strictMonoOn_tan.monotoneOn hu2 hv2 (by linarith)
      have hconc : ConcaveOn ℝ (Set.Ioo (-Real.pi) Real.pi) L :=
        AntitoneOn.concaveOn_of_deriv (convex_Ioo (-Real.pi) Real.pi) hL_cont hL_diff hL_anti
      have hineq : (1 - t) * L x + t * L y ≤ L z := by
        simpa [z, smul_eq_mul] using
          hconc.2 hx_mem hy_mem (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
      have hxpos : 0 < p1 x := p1_pos_iff.mpr hx
      have hypos : 0 < p1 y := p1_pos_iff.mpr hy
      have hzpos : 0 < p1 z := p1_pos_iff.mpr hz
      show (p1 x) ^ (1 - t) * (p1 y) ^ t ≤ p1 z
      rw [Real.rpow_def_of_pos hxpos, Real.rpow_def_of_pos hypos, ← Real.exp_add,
        ← Real.exp_log hzpos]
      apply Real.exp_le_exp.mpr
      have hcomm : Real.log (p1 x) * (1 - t) + Real.log (p1 y) * t =
          (1 - t) * L x + t * L y := by
        dsimp [L]
        ring
      rw [hcomm]
      exact hineq
    · have hpy : p1 y = 0 := p1_eq_zero_of_pi_le (not_lt.mp hy)
      show (p1 x) ^ (1 - t) * (p1 y) ^ t ≤ p1 ((1 - t) * x + t * y)
      rw [hpy, Real.zero_rpow ht0.ne', mul_zero]
      exact p1_nonneg _
  · have hpx : p1 x = 0 := p1_eq_zero_of_pi_le (not_lt.mp hx)
    show (p1 x) ^ (1 - t) * (p1 y) ^ t ≤ p1 ((1 - t) * x + t * y)
    rw [hpx, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]
    exact p1_nonneg _

private lemma p1_tan_change_of_vars_aux (g : ℝ → ℝ) :
    ∫ t in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (t / 2)) * p1 t =
      ∫ s : ℝ, g s * (2 / (Real.pi * (1 + s ^ 2) ^ 2)) := by
  let f : ℝ → ℝ := fun s => 2 * Real.arctan s
  let f' : ℝ → ℝ := fun s => 2 / (1 + s ^ 2)
  let F' : ℝ → ℝ →L[ℝ] ℝ := fun s => ContinuousLinearMap.toSpanSingleton ℝ (f' s)
  have hf_deriv : ∀ s ∈ (Set.univ : Set ℝ), HasFDerivWithinAt f (F' s) Set.univ s := by
    intro s _
    have hd : HasDerivAt f (f' s) s := by
      refine ((Real.hasDerivAt_arctan s).const_mul 2).congr_deriv ?_
      dsimp [f']
      rw [mul_one_div]
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have hf_inj : Set.InjOn f Set.univ := by
    intro a _ b _ hab
    exact Real.arctan_injective (by dsimp [f] at hab; linarith)
  have himg : f '' Set.univ = Set.Ioo (-Real.pi) Real.pi := by
    ext t
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioo]
    constructor
    · rintro ⟨s, rfl⟩
      dsimp [f]
      exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan s],
             by linarith [Real.arctan_lt_pi_div_two s]⟩
    · rintro ⟨ht1, ht2⟩
      refine ⟨Real.tan (t / 2), ?_⟩
      dsimp [f]
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure ℝ) MeasurableSet.univ hf_deriv hf_inj
    (fun t => g (Real.tan (t / 2)) * p1 t)
  rw [himg, MeasureTheory.Measure.restrict_univ] at hcov
  rw [hcov]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have hdet : (F' s).det = f' s := ContinuousLinearMap.det_toSpanSingleton (f' s)
  have habs : |f' s| = 2 / (1 + s ^ 2) := by
    dsimp [f']
    exact abs_of_nonneg (by positivity)
  have hf_le : |f s| ≤ Real.pi := by
    dsimp [f]
    exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan s],
      by linarith [Real.arctan_lt_pi_div_two s]⟩
  have hf_half : f s / 2 = Real.arctan s := by
    dsimp [f]
    ring
  have hp1_val : p1 (f s) = 1 / (Real.pi * (1 + s ^ 2)) := by
    unfold p1
    split_ifs
    rw [hf_half, Real.cos_sq_arctan s, div_div, mul_comm (1 + s ^ 2) Real.pi]
  rw [hdet, smul_eq_mul, habs, hf_half, Real.tan_arctan s, hp1_val]
  simp only [div_eq_mul_inv, mul_inv, ← inv_pow]
  ring

lemma p1_tan_change_of_vars {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ s, 0 ≤ g s) :
    ∫ t in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (t / 2)) * p1 t =
      ∫ s : ℝ, g s * (2 / (Real.pi * (1 + s ^ 2) ^ 2)) := by
  let _ := hg_meas
  let _ := hg_nonneg
  exact p1_tan_change_of_vars_aux g

end KomlosConjecture.Init.Cosine1D

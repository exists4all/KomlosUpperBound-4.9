import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.GaussianMixture1D

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable def stdGaussPdf (g : ℝ) : ℝ :=
  Real.exp (-g ^ 2 / 2) / Real.sqrt (2 * Real.pi)

noncomputable def chi2_3Pdf (u : ℝ) : ℝ :=
  if 0 < u then Real.sqrt u / Real.sqrt (2 * Real.pi) * Real.exp (-u / 2) else 0

noncomputable def tanCosinePdf (s : ℝ) : ℝ :=
  2 / (Real.pi * (1 + s ^ 2) ^ 2)

lemma stdGaussPdf_pos (g : ℝ) : 0 < stdGaussPdf g := by
  unfold stdGaussPdf
  positivity

lemma stdGaussPdf_nonneg (g : ℝ) : 0 ≤ stdGaussPdf g :=
  (stdGaussPdf_pos g).le

lemma continuous_stdGaussPdf : Continuous stdGaussPdf := by
  unfold stdGaussPdf
  exact (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const 2)).div_const _

lemma measurable_stdGaussPdf : Measurable stdGaussPdf :=
  continuous_stdGaussPdf.measurable

lemma chi2_3Pdf_nonneg (u : ℝ) : 0 ≤ chi2_3Pdf u := by
  unfold chi2_3Pdf
  split_ifs
  · positivity
  · exact le_rfl

lemma chi2_3Pdf_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < chi2_3Pdf u := by
  unfold chi2_3Pdf
  rw [ite_eq_left hu]
  positivity

lemma measurable_chi2_3Pdf : Measurable chi2_3Pdf := by
  unfold chi2_3Pdf
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((Real.continuous_sqrt.div_const _).mul
    (Real.continuous_exp.comp (continuous_id.neg.div_const 2))).measurable

lemma tanCosinePdf_pos (s : ℝ) : 0 < tanCosinePdf s := by
  unfold tanCosinePdf
  positivity

lemma tanCosinePdf_nonneg (s : ℝ) : 0 ≤ tanCosinePdf s :=
  (tanCosinePdf_pos s).le

lemma continuous_tanCosinePdf : Continuous tanCosinePdf := by
  unfold tanCosinePdf
  refine continuous_const.div
    (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).pow 2)) ?_
  intro s
  exact ne_of_gt (by positivity)

lemma measurable_tanCosinePdf : Measurable tanCosinePdf :=
  continuous_tanCosinePdf.measurable

lemma stdGaussPdf_integral_eq_one : ∫ g : ℝ, stdGaussPdf g = 1 := by
  have h_eq : (fun g : ℝ => stdGaussPdf g) =
      fun g => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * g ^ 2) := by
    ext g
    have h_exp : -g ^ 2 / 2 = -(1 / 2 : ℝ) * g ^ 2 := by ring
    simp only [stdGaussPdf, h_exp, div_eq_inv_mul]
  rw [h_eq, integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have h_pi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by
    field_simp
  rw [h_pi]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma chi2_3Pdf_integral_eq_one : ∫ u in Set.Ioi 0, chi2_3Pdf u = 1 := by
  have h_eq : Set.EqOn chi2_3Pdf
      (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (u ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * u))))
      (Set.Ioi 0) := by
    intro u hu
    have hu_pos : 0 < u := hu
    simp only [chi2_3Pdf, ite_eq_left hu_pos, Real.sqrt_eq_rpow]
    have h1 : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    have h2 : -u / 2 = -((1 / 2 : ℝ) * u) := by ring
    rw [h1, h2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (3 / 2 : ℝ)) (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)]
  have h_pow : (1 / (1 / 2 : ℝ)) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.sqrt_eq_rpow]
  have h_gamma : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (s := (1 / 2 : ℝ)) (by norm_num), Real.Gamma_one_half_eq]
  have h_sqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [h_pow, h_gamma, h_sqrt]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ *
          (2 * Real.sqrt 2 * ((1 / 2 : ℝ) * Real.sqrt Real.pi))
      = (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2 * Real.sqrt Real.pi) := by ring
    _ = 1 := inv_mul_cancel₀ (mul_ne_zero h2 hpi)

lemma stdGaussPdf_second_moment_eq_one : ∫ g : ℝ, g ^ 2 * stdGaussPdf g = 1 := by
  have h_even : ∫ g : ℝ, g ^ 2 * stdGaussPdf g =
      2 * ∫ g in Set.Ioi (0 : ℝ), g ^ 2 * stdGaussPdf g := by
    rw [← integral_comp_abs (f := fun x : ℝ => x ^ 2 * stdGaussPdf x)]
    exact integral_congr_ae (Eventually.of_forall fun g => by simp only [stdGaussPdf, sq_abs])
  have h_cov : ∫ u in Set.Ioi (0 : ℝ), chi2_3Pdf u =
      ∫ x in Set.Ioi (0 : ℝ), |2 * x| • chi2_3Pdf (x ^ 2) := by
    have h_img : (fun x : ℝ => x ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
      ext u
      simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact sq_pos_of_pos hx
      · intro hu
        exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
    have h_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Set.Ioi 0) x := by
      intro x _
      have hd : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x)
      exact hd.hasDerivWithinAt
    have h_inj : Set.InjOn (fun x : ℝ => x ^ 2) (Set.Ioi (0 : ℝ)) := by
      intro x hx y hy hxy
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · nlinarith [Set.mem_Ioi.mp hx]
      · rfl
      · nlinarith [Set.mem_Ioi.mp hy]
    have h_cov' :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj chi2_3Pdf
    rwa [h_img] at h_cov'
  have h_integrand : Set.EqOn (fun x : ℝ => |2 * x| • chi2_3Pdf (x ^ 2))
      (fun x : ℝ => 2 * (x ^ 2 * stdGaussPdf x)) (Set.Ioi 0) := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    simp only [smul_eq_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hx_pos),
      chi2_3Pdf, ite_eq_left hx2_pos, Real.sqrt_sq hx_pos.le, stdGaussPdf]
    ring
  rw [h_even, ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioi h_integrand, ← h_cov]
  exact chi2_3Pdf_integral_eq_one

lemma chi2_3Pdf_inv_moment_eq_one : ∫ u in Set.Ioi 0, u⁻¹ * chi2_3Pdf u = 1 := by
  have h_eq : Set.EqOn (fun u : ℝ => u⁻¹ * chi2_3Pdf u)
      (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        (u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * u))))
      (Set.Ioi 0) := by
    intro u hu
    have hu_pos : 0 < u := hu
    simp only [chi2_3Pdf, ite_eq_left hu_pos]
    rw [Real.sqrt_eq_rpow u]
    have h1 : u⁻¹ * u ^ (1 / 2 : ℝ) = u ^ ((1 / 2 : ℝ) - 1) := by
      rw [← Real.rpow_neg_one u, ← Real.rpow_add hu_pos]
      congr 1
      norm_num
    have h2 : -u / 2 = -((1 / 2 : ℝ) * u) := by ring
    calc u⁻¹ * (u ^ (1 / 2 : ℝ) / Real.sqrt (2 * Real.pi) * Real.exp (-u / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * ((u⁻¹ * u ^ (1 / 2 : ℝ)) * Real.exp (-u / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            (u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 / 2 : ℝ) * u))) := by
          rw [h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (1 / 2 : ℝ)) (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)]
  have h_pow : (1 / (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
    rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num, Real.sqrt_eq_rpow]
  have h_sqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) Real.pi
  rw [h_pow, Real.Gamma_one_half_eq, h_sqrt]
  exact inv_mul_cancel₀
    (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne')

lemma integrable_tanCosinePdf : Integrable tanCosinePdf := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
    measurable_tanCosinePdf.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  have h1 : 1 ≤ 1 + s ^ 2 := by linarith [sq_nonneg s]
  have h2 : 1 + s ^ 2 ≤ (1 + s ^ 2) ^ 2 := by nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (tanCosinePdf_nonneg s)]
  unfold tanCosinePdf
  rw [div_le_iff₀ (by positivity)]
  calc (2 : ℝ) = (2 / Real.pi * Real.pi) * ((1 + s ^ 2)⁻¹ * (1 + s ^ 2)) := by
        rw [div_mul_cancel₀ (2 : ℝ) Real.pi_ne_zero,
          inv_mul_cancel₀ (show 1 + s ^ 2 ≠ 0 by positivity), mul_one]
    _ = 2 / Real.pi * (1 + s ^ 2)⁻¹ * (Real.pi * (1 + s ^ 2)) := by ring
    _ ≤ 2 / Real.pi * (1 + s ^ 2)⁻¹ * (Real.pi * (1 + s ^ 2) ^ 2) := by gcongr

lemma tanCosinePdf_integral_eq_one : ∫ s : ℝ, tanCosinePdf s = 1 := by
  let F : ℝ → ℝ := fun s => s / (1 + s ^ 2) + Real.arctan s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (2 / (1 + s ^ 2) ^ 2) s := by
    intro s
    have h_den_ne : 1 + s ^ 2 ≠ 0 := by positivity
    have h_den : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s := by
      refine ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).congr_deriv ?_
      simp
    have h_quot : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
        ((1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) s :=
      (hasDerivAt_id s).div h_den h_den_ne
    have h_arc := Real.hasDerivAt_arctan s
    refine (h_quot.add h_arc).congr_deriv ?_
    field_simp; ring
  have h_div_top : Tendsto (fun s : ℝ => s / (1 + s ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      rw [div_le_iff₀ (by positivity)]
      calc s = s⁻¹ * s ^ 2 := by
            have hs0 : s ≠ 0 := hs.ne'
            field_simp
        _ ≤ s⁻¹ * (1 + s ^ 2) := by
            gcongr
            linarith
  have h_div_bot : Tendsto (fun s : ℝ => s / (1 + s ^ 2)) atBot (𝓝 0) := by
    have h_neg : Tendsto (fun s : ℝ => -((-s) / (1 + (-s) ^ 2))) atBot (𝓝 (-0)) :=
      (h_div_top.comp tendsto_neg_atBot_atTop).neg
    rw [neg_zero] at h_neg
    refine h_neg.congr fun s => ?_
    ring
  have hF_top : Tendsto F atTop (𝓝 (Real.pi / 2)) := by
    simpa using h_div_top.add (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hF_bot : Tendsto F atBot (𝓝 (-(Real.pi / 2))) := by
    simpa using h_div_bot.add (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
  have h_int : Integrable (fun s : ℝ => 2 / (1 + s ^ 2) ^ 2) := by
    refine (integrable_tanCosinePdf.const_mul Real.pi).congr (Eventually.of_forall fun s => ?_)
    unfold tanCosinePdf
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
  have h_val : ∫ s : ℝ, 2 / (1 + s ^ 2) ^ 2 = Real.pi := by
    rw [integral_of_hasDerivAt_of_tendsto hF_deriv h_int hF_bot hF_top]
    ring
  have h_tan_eq : tanCosinePdf = fun s : ℝ => Real.pi⁻¹ * (2 / (1 + s ^ 2) ^ 2) := by
    ext s
    unfold tanCosinePdf
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
  rw [h_tan_eq, integral_const_mul, h_val]
  exact inv_mul_cancel₀ Real.pi_ne_zero

lemma lintegral_tanCosine_eq_mixture {h : ℝ → ENNReal} (hh : Measurable h) :
    ∫⁻ s : ℝ, h s * ENNReal.ofReal (tanCosinePdf s) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        (∫⁻ g : ℝ, h (g / Real.sqrt u) * ENNReal.ofReal (stdGaussPdf g)) *
          ENNReal.ofReal (chi2_3Pdf u) := by
  symm
  have h_inner : ∀ u ∈ Set.Ioi (0 : ℝ),
      (∫⁻ g : ℝ, h (g / Real.sqrt u) * ENNReal.ofReal (stdGaussPdf g)) *
          ENNReal.ofReal (chi2_3Pdf u) =
        ∫⁻ s : ℝ, h s * ENNReal.ofReal ((1 / (2 * Real.pi)) *
          (u * Real.exp (-(((1 + s ^ 2) / 2) * u)))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hc : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    let G : ℝ → ENNReal := fun s => h s * ENNReal.ofReal (stdGaussPdf (s * Real.sqrt u))
    have hG : Measurable G :=
      hh.mul (ENNReal.measurable_ofReal.comp
        (measurable_stdGaussPdf.comp (measurable_id.mul_const (Real.sqrt u))))
    have h_map :
        ∫⁻ g : ℝ, h (g / Real.sqrt u) * ENNReal.ofReal (stdGaussPdf g) =
          ENNReal.ofReal (Real.sqrt u) * ∫⁻ s : ℝ, G s := by
      have h_lhs :
          (∫⁻ g : ℝ, h (g / Real.sqrt u) * ENNReal.ofReal (stdGaussPdf g)) =
            ∫⁻ g : ℝ, G (g * (Real.sqrt u)⁻¹) := by
        refine lintegral_congr fun g => ?_
        dsimp [G]
        rw [div_eq_mul_inv, inv_mul_cancel_right₀ hc.ne']
      have h_meas_map :
          Measure.map (fun g : ℝ => g * (Real.sqrt u)⁻¹) volume =
            ENNReal.ofReal (Real.sqrt u) • volume := by
        rw [Real.map_volume_mul_right (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]
      have h_scale_meas : Measurable (fun g : ℝ => g * (Real.sqrt u)⁻¹) :=
        measurable_id.mul_const _
      rw [h_lhs, ← lintegral_map hG h_scale_meas,
        h_meas_map, lintegral_smul_measure, smul_eq_mul]
    rw [h_map, mul_comm (ENNReal.ofReal (Real.sqrt u)) (∫⁻ s : ℝ, G s), mul_assoc,
      ← lintegral_mul_const (ENNReal.ofReal (Real.sqrt u) * ENNReal.ofReal (chi2_3Pdf u)) hG]
    refine lintegral_congr fun s => ?_
    dsimp [G]
    rw [mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul hc.le,
      ← ENNReal.ofReal_mul (stdGaussPdf_nonneg (s * Real.sqrt u))]
    congr 1
    have h_sqrt_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
    have h_sq_u : (s * Real.sqrt u) ^ 2 = s ^ 2 * u := by
      rw [mul_pow, Real.sq_sqrt hu_pos.le]
    have h_sqrt_pi : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
        (2 * Real.pi)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have h_exp : Real.exp (-(s * Real.sqrt u) ^ 2 / 2) * Real.exp (-u / 2) =
        Real.exp (-(((1 + s ^ 2) / 2) * u)) := by
      rw [← Real.exp_add, h_sq_u]
      congr 1
      ring
    simp only [stdGaussPdf, chi2_3Pdf, ite_eq_left hu_pos]
    calc (Real.exp (-(s * Real.sqrt u) ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
            (Real.sqrt u * (Real.sqrt u / Real.sqrt (2 * Real.pi) * Real.exp (-u / 2)))
        = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            ((Real.sqrt u * Real.sqrt u) *
              (Real.exp (-(s * Real.sqrt u) ^ 2 / 2) * Real.exp (-u / 2))) := by ring
      _ = (2 * Real.pi)⁻¹ * (u * Real.exp (-(((1 + s ^ 2) / 2) * u))) := by
          rw [h_sqrt_pi, h_sqrt_u, h_exp]
      _ = (1 / (2 * Real.pi)) * (u * Real.exp (-(((1 + s ^ 2) / 2) * u))) := by
          rw [one_div]
  rw [setLIntegral_congr_fun measurableSet_Ioi h_inner]
  let F : ℝ × ℝ → ENNReal := fun p =>
    h p.2 * ENNReal.ofReal ((1 / (2 * Real.pi)) * (p.1 * Real.exp (-(((1 + p.2 ^ 2) / 2) * p.1))))
  have hF_meas : Measurable F := by
    refine (hh.comp measurable_snd).mul (ENNReal.measurable_ofReal.comp (Continuous.measurable ?_))
    refine continuous_const.mul (continuous_fst.mul (Real.continuous_exp.comp ?_))
    exact (((continuous_const.add (continuous_snd.pow 2)).div_const 2).mul continuous_fst).neg
  have h_tonelli :
      (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ s : ℝ, F (u, s)) =
        ∫⁻ s : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), F (u, s) := by
    have hF_ae : AEMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
      hF_meas.aemeasurable
    calc (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ s : ℝ, F (u, s))
        = ∫⁻ z : ℝ × ℝ, F z ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
          (lintegral_prod (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume) F hF_ae).symm
      _ = ∫⁻ s : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), F (u, s) :=
          lintegral_prod_symm (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := volume) F hF_ae
  rw [show (∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ s : ℝ, F (u, s)) =
      ∫⁻ s : ℝ, ∫⁻ u in Set.Ioi (0 : ℝ), F (u, s) from h_tonelli]
  refine lintegral_congr fun s => ?_
  let r : ℝ := (1 + s ^ 2) / 2
  have hr : 0 < r := by positivity
  let k : ℝ → ℝ := fun u => (1 / (2 * Real.pi)) * (u * Real.exp (-(r * u)))
  have hk_meas : Measurable fun u : ℝ => ENNReal.ofReal (k u) := by
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    exact continuous_const.mul (continuous_id.mul
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg)))
  change ∫⁻ u in Set.Ioi (0 : ℝ), h s * ENNReal.ofReal (k u) =
    h s * ENNReal.ofReal (tanCosinePdf s)
  rw [lintegral_const_mul (h s) hk_meas]
  congr 1
  have hk_int_eq : ∫ u in Set.Ioi (0 : ℝ), k u = tanCosinePdf s := by
    have h_eq : Set.EqOn k
        (fun u : ℝ => (1 / (2 * Real.pi)) * (u ^ ((2 : ℝ) - 1) * Real.exp (-(r * u))))
        (Set.Ioi 0) := by
      intro u _
      dsimp [k]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := r) (by norm_num) hr]
    have h_gamma2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num,
        Real.Gamma_add_one (s := (1 : ℝ)) one_ne_zero, Real.Gamma_one, mul_one]
    rw [h_gamma2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold tanCosinePdf
    dsimp [r]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hden : 1 + s ^ 2 ≠ 0 := by positivity
    field_simp
  have hk_intble : IntegrableOn k (Set.Ioi (0 : ℝ)) :=
    Integrable.of_integral_ne_zero (by rw [hk_int_eq]; exact (tanCosinePdf_pos s).ne')
  have hk_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] k :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
      have hu0 : 0 < u := hu
      dsimp [k]
      positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hk_intble hk_nn, hk_int_eq]

lemma integral_tanCosine_eq_mixture {h : ℝ → ℝ} (hh_meas : Measurable h)
    (hh_nonneg : ∀ x, 0 ≤ h x) (hh_int : Integrable (fun s => h s * tanCosinePdf s)) :
    Integrable (fun p : ℝ × ℝ => h (p.2 / Real.sqrt p.1) * stdGaussPdf p.2 * chi2_3Pdf p.1)
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod volume) ∧
    ∫ s : ℝ, h s * tanCosinePdf s =
      ∫ u in Set.Ioi 0, (∫ g : ℝ, h (g / Real.sqrt u) * stdGaussPdf g) * chi2_3Pdf u := by
  let μ : Measure (ℝ × ℝ) := (Measure.restrict volume (Set.Ioi (0 : ℝ))).prod volume
  let f : ℝ × ℝ → ℝ := fun p => h (p.2 / Real.sqrt p.1) * stdGaussPdf p.2 * chi2_3Pdf p.1
  have hf_meas : Measurable f := by
    refine ((hh_meas.comp ?_).mul (measurable_stdGaussPdf.comp measurable_snd)).mul
      (measurable_chi2_3Pdf.comp measurable_fst)
    exact measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst)
  have hf_nonneg : ∀ p : ℝ × ℝ, 0 ≤ f p := fun p =>
    mul_nonneg (mul_nonneg (hh_nonneg _) (stdGaussPdf_nonneg _)) (chi2_3Pdf_nonneg _)
  have hf_nonneg_ae : 0 ≤ᵐ[μ] f := Eventually.of_forall hf_nonneg
  have h_prod_lint :
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) ∂μ = ENNReal.ofReal (∫ s : ℝ, h s * tanCosinePdf s) := by
    have hh_enn_meas : Measurable (fun x : ℝ => ENNReal.ofReal (h x)) :=
      ENNReal.measurable_ofReal.comp hh_meas
    have h_mix := lintegral_tanCosine_eq_mixture hh_enn_meas
    have h_lhs :
        (∫⁻ s : ℝ, ENNReal.ofReal (h s) * ENNReal.ofReal (tanCosinePdf s)) =
          ENNReal.ofReal (∫ s : ℝ, h s * tanCosinePdf s) := by
      have h_eq :
          (∫⁻ s : ℝ, ENNReal.ofReal (h s) * ENNReal.ofReal (tanCosinePdf s)) =
            ∫⁻ s : ℝ, ENNReal.ofReal (h s * tanCosinePdf s) :=
        lintegral_congr fun s => (ENNReal.ofReal_mul (hh_nonneg s)).symm
      rw [h_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hh_int
        (Eventually.of_forall fun s => mul_nonneg (hh_nonneg s) (tanCosinePdf_nonneg s))).symm
    have h_rhs :
        (∫⁻ u in Set.Ioi (0 : ℝ),
          (∫⁻ g : ℝ, ENNReal.ofReal (h (g / Real.sqrt u)) * ENNReal.ofReal (stdGaussPdf g)) *
            ENNReal.ofReal (chi2_3Pdf u)) =
          ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (f p) ∂μ := by
      have h_in : ∀ u : ℝ,
          (∫⁻ g : ℝ, ENNReal.ofReal (h (g / Real.sqrt u)) * ENNReal.ofReal (stdGaussPdf g)) *
            ENNReal.ofReal (chi2_3Pdf u) =
            ∫⁻ g : ℝ, ENNReal.ofReal (f (u, g)) := by
        intro u
        rw [← lintegral_mul_const' (ENNReal.ofReal (chi2_3Pdf u)) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun g => ?_
        dsimp [f]
        rw [← ENNReal.ofReal_mul (hh_nonneg (g / Real.sqrt u)),
          ← ENNReal.ofReal_mul (mul_nonneg (hh_nonneg (g / Real.sqrt u)) (stdGaussPdf_nonneg g))]
      simp_rw [h_in]
      exact (lintegral_prod (μ := Measure.restrict volume (Set.Ioi (0 : ℝ))) (ν := volume)
        (fun p : ℝ × ℝ => ENNReal.ofReal (f p))
        (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable).symm
    rw [← h_rhs, ← h_mix, h_lhs]
  have hf_int : Integrable f μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hf_nonneg_ae).mp ?_
    rw [h_prod_lint]
    exact ENNReal.ofReal_ne_top
  refine ⟨hf_int, ?_⟩
  have h_ofReal_eq :
      ENNReal.ofReal (∫ s : ℝ, h s * tanCosinePdf s) = ENNReal.ofReal (∫ p : ℝ × ℝ, f p ∂μ) := by
    rw [← h_prod_lint]
    exact (ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg_ae).symm
  have h_real_eq : ∫ s : ℝ, h s * tanCosinePdf s = ∫ p : ℝ × ℝ, f p ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun s => mul_nonneg (hh_nonneg s) (tanCosinePdf_nonneg s))
      (integral_nonneg hf_nonneg)).mp h_ofReal_eq
  rw [h_real_eq, integral_prod (μ := Measure.restrict volume (Set.Ioi (0 : ℝ))) (ν := volume) f hf_int]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    integral_mul_const (chi2_3Pdf u) (fun g : ℝ => h (g / Real.sqrt u) * stdGaussPdf g))

end KomlosConjecture.Init.GaussianMixture1D

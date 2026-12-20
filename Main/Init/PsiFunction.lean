import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace KomlosConjecture.Init.PsiFunction

open MeasureTheory Filter
open scoped Topology

noncomputable def gaussDensity (g : ℝ) : ℝ :=
  Real.exp (-g ^ 2 / 2) / Real.sqrt (2 * Real.pi)

noncomputable def psi (x s : ℝ) : ℝ :=
  if 0 < s then ∫ g : ℝ, max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g else 0

noncomputable def psiDeriv (x s : ℝ) : ℝ :=
  x / Real.sqrt (2 * Real.pi * s) * Real.exp (-1 / (2 * s * x ^ 2))

noncomputable def psiDeriv2 (x s : ℝ) : ℝ :=
  x / (2 * Real.sqrt (2 * Real.pi) * s ^ ((3 : ℝ) / 2)) *
    (1 / (s * x ^ 2) - 1) * Real.exp (-1 / (2 * s * x ^ 2))

private lemma gaussDensity_nonneg (g : ℝ) : 0 ≤ gaussDensity g := by
  unfold gaussDensity
  exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)

private lemma continuous_gaussDensity : Continuous gaussDensity := by
  unfold gaussDensity
  exact (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _

private lemma abs_mul_exp_neg_half_sq_integrable :
    Integrable (fun g : ℝ => |g| * Real.exp (-g ^ 2 / 2)) := by
  have h0 : Integrable (fun g : ℝ => g * Real.exp (-(1 / 2 : ℝ) * g ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
  refine h0.abs.congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [show -(1 / 2 : ℝ) * g ^ 2 = -g ^ 2 / 2 by ring]

private lemma abs_mul_gaussDensity_integrable :
    Integrable (fun g : ℝ => |g| * gaussDensity g) := by
  have h := abs_mul_exp_neg_half_sq_integrable.div_const (Real.sqrt (2 * Real.pi))
  refine h.congr (ae_of_all _ fun g => ?_)
  simp [gaussDensity, mul_div_assoc]

private lemma integral_Ioi_mul_exp_neg_half_sq (a : ℝ) :
    ∫ t in Set.Ioi a, t * Real.exp (-t ^ 2 / 2) = Real.exp (-a ^ 2 / 2) := by
  have hderiv : ∀ t ∈ Set.Ioi a,
      HasDerivAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) (t * Real.exp (-t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-t) t := by
      have hp := ((hasDerivAt_pow 2 t).neg).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      simp
      ring
    have h2 := (h1.exp).neg
    refine h2.congr_deriv ?_
    ring
  have hcont : ContinuousWithinAt (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) (Set.Ici a) a := by
    have hc : Continuous (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) :=
      (Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).neg
    exact hc.continuousWithinAt
  have hint : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Set.Ioi a) := by
    have h0 : Integrable (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have h0' : Integrable (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) := by
      refine h0.congr (ae_of_all _ fun t => ?_)
      dsimp only
      rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
    exact h0'.integrableOn
  have htend : Tendsto (fun u : ℝ => -Real.exp (-u ^ 2 / 2)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun u : ℝ => -u ^ 2 / 2) atTop atBot := by
      rw [tendsto_atBot]
      intro b
      refine eventually_atTop.mpr ⟨max 1 (-2 * b), fun u hu => ?_⟩
      have h1 : 1 ≤ u := le_trans (le_max_left _ _) hu
      have hb : -2 * b ≤ u := le_trans (le_max_right _ _) hu
      have husq : u ≤ u ^ 2 := by nlinarith
      linarith
    simpa using (Real.tendsto_exp_atBot.comp hneg).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend]
  ring

private lemma integral_abs_mul_gaussDensity :
    ∫ g : ℝ, |g| * gaussDensity g = Real.sqrt (2 / Real.pi) := by
  have h1 : (fun g : ℝ => |g| * gaussDensity g) =
      fun g : ℝ => (|g| * Real.exp (-|g| ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
    ext g
    simp only [gaussDensity, sq_abs]
    ring
  rw [h1]
  have h2 := integral_comp_abs
    (f := fun t : ℝ => t * Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))
  rw [h2, integral_div, integral_Ioi_mul_exp_neg_half_sq 0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  calc 2 * (1 / (Real.sqrt 2 * Real.sqrt Real.pi))
      = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi) := by
        rw [Real.mul_self_sqrt (by norm_num), mul_one_div]
    _ = Real.sqrt 2 / Real.sqrt Real.pi :=
        mul_div_mul_left _ _ h2ne

private lemma integral_Ioi_zero_exp_neg_half_sq :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  have h : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) =
      fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t
    rw [show -t ^ 2 / 2 = -(1 / 2 : ℝ) * t ^ 2 by ring]
  rw [h, integral_gaussian_Ioi (1 / 2)]
  congr 2
  ring

private lemma integral_Ioi_exp_neg_half_sq_eq {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Set.Ioi a, Real.exp (-t ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) / 2 - ∫ t in (0 : ℝ)..a, Real.exp (-t ^ 2 / 2) := by
  have hint : Integrable (fun t : ℝ => Real.exp (-t ^ 2 / 2)) := by
    have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
      integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    refine h0.congr (ae_of_all _ fun t => ?_)
    dsimp only
    rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring]
  have hunion : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | ha')
      · exact h0
      · exact lt_of_le_of_lt ha ha'
    · intro h0
      rcases le_or_gt t a with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr hgt
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hsplit :
      (∫ t in Set.Ioc 0 a, Real.exp (-t ^ 2 / 2)) + ∫ t in Set.Ioi a, Real.exp (-t ^ 2 / 2) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) := by
    rw [← setIntegral_union hdisj measurableSet_Ioi
      hint.integrableOn hint.integrableOn, hunion]
  rw [← intervalIntegral.integral_of_le ha] at hsplit
  rw [integral_Ioi_zero_exp_neg_half_sq] at hsplit
  linarith

private lemma sqrt_two_div_pi_mul_sqrt_two_mul_pi_div_two :
    Real.sqrt (2 / Real.pi) * (Real.sqrt (2 * Real.pi) / 2) = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  calc (Real.sqrt 2 / Real.sqrt Real.pi) * (Real.sqrt 2 * Real.sqrt Real.pi / 2)
      = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt Real.pi / (Real.sqrt Real.pi * 2) := by ring
    _ = 2 * Real.sqrt Real.pi / (Real.sqrt Real.pi * 2) := by
        rw [Real.mul_self_sqrt (by norm_num)]
    _ = 1 := by
        field_simp [hpine]

private lemma hasDerivAt_real_sqrt {s : ℝ} (hs : 0 < s) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s := by
  have h : HasDerivAt (fun u : ℝ => u ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * s ^ ((1 / 2 : ℝ) - 1)) s :=
    Real.hasDerivAt_rpow_const (x := s) (p := (1 : ℝ) / 2) (Or.inl hs.ne')
  have heq : (fun u : ℝ => u ^ ((1 : ℝ) / 2)) = Real.sqrt := by
    ext u
    exact (Real.sqrt_eq_rpow u).symm
  rw [heq] at h
  refine h.congr_deriv ?_
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.le,
    ← Real.sqrt_eq_rpow]
  rw [one_div, one_div, mul_inv_rev]
  ring

lemma psi_nonneg (x s : ℝ) : 0 ≤ psi x s := by
  unfold psi
  split_ifs
  · refine integral_nonneg fun g => ?_
    exact mul_nonneg (le_max_right _ _) (gaussDensity_nonneg g)
  · exact le_rfl

lemma psi_zero_right (x : ℝ) : psi x 0 = 0 := by
  simp [psi]

lemma psi_integrable {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    Integrable (fun g : ℝ => max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g) := by
  have _ := hs
  have hdom : Integrable (fun g : ℝ => (x * Real.sqrt s) * (|g| * gaussDensity g)) :=
    abs_mul_gaussDensity_integrable.const_mul (x * Real.sqrt s)
  have hcont : Continuous (fun g : ℝ => max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g) :=
    (((continuous_const.mul continuous_abs).sub continuous_const).max continuous_const).mul
      continuous_gaussDensity
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have hnn : 0 ≤ max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g :=
    mul_nonneg (le_max_right _ _) (gaussDensity_nonneg g)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle : max (x * Real.sqrt s * |g| - 1) 0 ≤ x * Real.sqrt s * |g| :=
    max_le (by linarith) (mul_nonneg (mul_nonneg hx (Real.sqrt_nonneg s)) (abs_nonneg g))
  calc max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g
      ≤ (x * Real.sqrt s * |g|) * gaussDensity g :=
        mul_le_mul_of_nonneg_right hle (gaussDensity_nonneg g)
    _ = (x * Real.sqrt s) * (|g| * gaussDensity g) := by ring

lemma psi_mono_s {x s₁ s₂ : ℝ} (hx : 0 ≤ x) (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    psi x s₁ ≤ psi x s₂ := by
  by_cases h1 : 0 < s₁
  · have h2 : 0 < s₂ := lt_of_lt_of_le h1 hle
    have hs₂ : 0 ≤ s₂ := h2.le
    unfold psi
    rw [ite_eq_left h1, ite_eq_left h2]
    refine integral_mono (psi_integrable hx hs₁) (psi_integrable hx hs₂) fun g => ?_
    refine mul_le_mul_of_nonneg_right ?_ (gaussDensity_nonneg g)
    have hsqrt : Real.sqrt s₁ ≤ Real.sqrt s₂ := Real.sqrt_le_sqrt hle
    exact max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsqrt hx) (abs_nonneg g)) 1) le_rfl
  · have hzero : s₁ = 0 := le_antisymm (not_lt.mp h1) hs₁
    subst hzero
    rw [psi_zero_right]
    exact psi_nonneg x s₂

lemma psi_le_linear {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    psi x s ≤ x * Real.sqrt (2 / Real.pi) * Real.sqrt s := by
  by_cases hpos : 0 < s
  · unfold psi
    rw [ite_eq_left hpos]
    have hdom : Integrable (fun g : ℝ => (x * Real.sqrt s) * (|g| * gaussDensity g)) :=
      abs_mul_gaussDensity_integrable.const_mul (x * Real.sqrt s)
    calc ∫ g : ℝ, max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g
        ≤ ∫ g : ℝ, (x * Real.sqrt s) * (|g| * gaussDensity g) := by
          refine integral_mono (psi_integrable hx hs) hdom fun g => ?_
          have hle : max (x * Real.sqrt s * |g| - 1) 0 ≤ x * Real.sqrt s * |g| :=
            max_le (by linarith) (mul_nonneg (mul_nonneg hx (Real.sqrt_nonneg s)) (abs_nonneg g))
          calc max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g
              ≤ (x * Real.sqrt s * |g|) * gaussDensity g :=
                mul_le_mul_of_nonneg_right hle (gaussDensity_nonneg g)
            _ = (x * Real.sqrt s) * (|g| * gaussDensity g) := by ring
      _ = (x * Real.sqrt s) * ∫ g : ℝ, |g| * gaussDensity g := integral_const_mul _ _
      _ = x * Real.sqrt (2 / Real.pi) * Real.sqrt s := by
          rw [integral_abs_mul_gaussDensity]
          ring
  · have hzero : s = 0 := le_antisymm (not_lt.mp hpos) hs
    subst hzero
    rw [psi_zero_right]
    simp

lemma psi_le_mul_one_add {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    psi x s ≤ x * (1 + s) := by
  have h1 : Real.sqrt (2 / Real.pi) ≤ 1 := by
    calc Real.sqrt (2 / Real.pi) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
      _ = 1 := Real.sqrt_one
  have h2 : Real.sqrt s ≤ 1 + s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (Real.sqrt s - 1 / 2)]
  calc psi x s
      ≤ x * Real.sqrt (2 / Real.pi) * Real.sqrt s := psi_le_linear hx hs
    _ ≤ x * 1 * (1 + s) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 hx) h2 (Real.sqrt_nonneg s)
          (by positivity)
    _ = x * (1 + s) := by ring

lemma psi_eq_closed_form {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    psi x s =
      Real.sqrt (2 * s / Real.pi) * x * Real.exp (-1 / (2 * s * x ^ 2)) -
        Real.sqrt (2 / Real.pi) *
          ∫ t in Set.Ioi (1 / (x * Real.sqrt s)), Real.exp (-t ^ 2 / 2) := by
  unfold psi
  rw [ite_eq_left hs]
  let F : ℝ → ℝ := fun t =>
    max (x * Real.sqrt s * t - 1) 0 * (Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi))
  have heq : (fun g : ℝ => max (x * Real.sqrt s * |g| - 1) 0 * gaussDensity g) =
      fun g : ℝ => F |g| := by
    ext g
    simp [F, gaussDensity, sq_abs]
  rw [heq, integral_comp_abs (f := F)]
  have hF_int : Integrable F := by
    have hdom : Integrable (fun t : ℝ => (x * Real.sqrt s) * (|t| * gaussDensity t)) :=
      abs_mul_gaussDensity_integrable.const_mul (x * Real.sqrt s)
    have hcont : Continuous F :=
      (((continuous_const.mul continuous_id).sub continuous_const).max continuous_const).mul
        ((Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)).div_const _)
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have hnn : 0 ≤ F t :=
      mul_nonneg (le_max_right _ _) (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle : max (x * Real.sqrt s * t - 1) 0 ≤ x * Real.sqrt s * |t| := by
      refine max_le ?_ (mul_nonneg (mul_nonneg hx.le (Real.sqrt_nonneg s)) (abs_nonneg t))
      have ht : t ≤ |t| := le_abs_self t
      have hxs : 0 ≤ x * Real.sqrt s := mul_nonneg hx.le (Real.sqrt_nonneg s)
      linarith [mul_le_mul_of_nonneg_left ht hxs]
    calc F t
        ≤ (x * Real.sqrt s * |t|) * (Real.exp (-t ^ 2 / 2) / Real.sqrt (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_right hle (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      _ = (x * Real.sqrt s) * (|t| * gaussDensity t) := by
          simp only [gaussDensity]
          ring
  let a : ℝ := 1 / (x * Real.sqrt s)
  have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have ha_pos : 0 < a := by
    dsimp [a]
    exact one_div_pos.mpr (mul_pos hx (Real.sqrt_pos.mpr hs))
  have hunion : Set.Ioc 0 a ∪ Set.Ioi a = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨h0, _⟩ | ha')
      · exact h0
      · exact lt_trans ha_pos ha'
    · intro h0
      rcases le_or_gt t a with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr hgt
  have hdisj : Disjoint (Set.Ioc 0 a) (Set.Ioi a) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  have hsplit :
      ∫ t in Set.Ioi (0 : ℝ), F t =
        (∫ t in Set.Ioc 0 a, F t) + ∫ t in Set.Ioi a, F t := by
    rw [← hunion,
      setIntegral_union hdisj measurableSet_Ioi
        hF_int.integrableOn hF_int.integrableOn]
  have hzero : ∫ t in Set.Ioc 0 a, F t = 0 := by
    have hEq : Set.EqOn F (fun _ => 0) (Set.Ioc 0 a) := by
      intro t ht
      have htle : t ≤ a := ht.2
      have hxs : 0 < x * Real.sqrt s := mul_pos hx (Real.sqrt_pos.mpr hs)
      have hprod : x * Real.sqrt s * t ≤ 1 := by
        calc x * Real.sqrt s * t ≤ x * Real.sqrt s * a := mul_le_mul_of_nonneg_left htle hxs.le
          _ = 1 := by
              dsimp [a]
              exact mul_one_div_cancel (mul_ne_zero hx.ne' hsne)
      have hmax : max (x * Real.sqrt s * t - 1) 0 = 0 := max_eq_right (by linarith)
      simp [F, hmax]
    rw [setIntegral_congr_fun measurableSet_Ioc hEq]
    simp
  have htail :
      ∫ t in Set.Ioi a, F t =
        (x * Real.sqrt s / Real.sqrt (2 * Real.pi)) *
            (∫ t in Set.Ioi a, t * Real.exp (-t ^ 2 / 2)) -
          (1 / Real.sqrt (2 * Real.pi)) * ∫ t in Set.Ioi a, Real.exp (-t ^ 2 / 2) := by
    have hint1 : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 2)) (Set.Ioi a) := by
      have h0 : Integrable (fun t : ℝ => t * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
        integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      exact (h0.congr (ae_of_all _ fun t => by
        dsimp only
        rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring])).integrableOn
    have hint2 : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2 / 2)) (Set.Ioi a) := by
      have h0 : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) :=
        integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
      exact (h0.congr (ae_of_all _ fun t => by
        dsimp only
        rw [show -(1 / 2 : ℝ) * t ^ 2 = -t ^ 2 / 2 by ring])).integrableOn
    have hEq :
        Set.EqOn F
          (fun t => (x * Real.sqrt s / Real.sqrt (2 * Real.pi)) * (t * Real.exp (-t ^ 2 / 2)) -
            (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2))
          (Set.Ioi a) := by
      intro t ht
      have hxs : 0 < x * Real.sqrt s := mul_pos hx (Real.sqrt_pos.mpr hs)
      have h1lt : 1 < x * Real.sqrt s * t := by
        calc 1 = x * Real.sqrt s * a := by
              dsimp [a]
              exact (mul_one_div_cancel (mul_ne_zero hx.ne' hsne)).symm
          _ < x * Real.sqrt s * t := mul_lt_mul_of_pos_left ht hxs
      have hmax : max (x * Real.sqrt s * t - 1) 0 = x * Real.sqrt s * t - 1 :=
        max_eq_left (by linarith)
      dsimp [F]
      rw [hmax]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,
      integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hsplit, hzero, zero_add, htail, integral_Ioi_mul_exp_neg_half_sq a]
  have ha_sq : -a ^ 2 / 2 = -1 / (2 * s * x ^ 2) := by
    dsimp [a]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs.le]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [ha_sq]
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc1 : 2 * (x * Real.sqrt s / Real.sqrt (2 * Real.pi)) = Real.sqrt (2 * s / Real.pi) * x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
      Real.sqrt_div (by positivity) Real.pi,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) s]
    calc 2 * (x * Real.sqrt s / (Real.sqrt 2 * Real.sqrt Real.pi))
        = (Real.sqrt 2 * Real.sqrt 2) * (x * Real.sqrt s / (Real.sqrt 2 * Real.sqrt Real.pi)) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = (Real.sqrt 2 * (Real.sqrt 2 * x * Real.sqrt s)) / (Real.sqrt 2 * Real.sqrt Real.pi) := by
          ring
      _ = (Real.sqrt 2 * x * Real.sqrt s) / Real.sqrt Real.pi :=
          mul_div_mul_left _ _ h2ne
      _ = Real.sqrt 2 * Real.sqrt s / Real.sqrt Real.pi * x := by
          ring
  have hc2 : 2 * (1 / Real.sqrt (2 * Real.pi)) = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
    calc 2 * (1 / (Real.sqrt 2 * Real.sqrt Real.pi))
        = (Real.sqrt 2 * Real.sqrt 2) * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) := by
          rw [Real.mul_self_sqrt (by norm_num)]
      _ = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi) := by
          rw [mul_one_div]
      _ = Real.sqrt 2 / Real.sqrt Real.pi :=
          mul_div_mul_left _ _ h2ne
  rw [mul_sub, ← mul_assoc, hc1, ← mul_assoc, hc2]

lemma psi_at_one_integral {x : ℝ} (hx : 0 < x) :
    psi x 1 = Real.sqrt (2 / Real.pi) * x * Real.exp (-(1 / x) ^ 2 / 2) - 1 +
      Real.sqrt (2 / Real.pi) * ∫ t in (0 : ℝ)..(1 / x), Real.exp (-t ^ 2 / 2) := by
  rw [psi_eq_closed_form hx one_pos]
  rw [show (2 * (1 : ℝ) / Real.pi) = 2 / Real.pi by ring]
  rw [show (-1 : ℝ) / (2 * 1 * x ^ 2) = -(1 / x) ^ 2 / 2 by
    rw [div_pow, one_pow]
    field_simp [hx.ne']]
  rw [Real.sqrt_one, mul_one,
    integral_Ioi_exp_neg_half_sq_eq (by positivity : (0 : ℝ) ≤ 1 / x)]
  rw [mul_sub, sqrt_two_div_pi_mul_sqrt_two_mul_pi_div_two]
  ring

lemma psi_at_one_le {x : ℝ} (hx : 0 < x) :
    psi x 1 ≤ Real.sqrt (2 / Real.pi) * x * Real.exp (-(1 / x) ^ 2 / 2) := by
  rw [psi_eq_closed_form hx one_pos]
  rw [show (2 * (1 : ℝ) / Real.pi) = 2 / Real.pi by ring]
  rw [show (-1 : ℝ) / (2 * 1 * x ^ 2) = -(1 / x) ^ 2 / 2 by
    rw [div_pow, one_pow]
    field_simp [hx.ne']]
  have htail_nonneg :
      0 ≤ Real.sqrt (2 / Real.pi) *
        ∫ t in Set.Ioi (1 / (x * Real.sqrt 1)), Real.exp (-t ^ 2 / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  linarith

lemma psi_hasDerivAt {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    HasDerivAt (psi x) (psiDeriv x s) s := by
  let g : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / 2)
  let a : ℝ → ℝ := fun u => 1 / (x * Real.sqrt u)
  have hsqrt_s : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s :=
    hasDerivAt_real_sqrt hs
  have h1 : HasDerivAt (fun u : ℝ => Real.sqrt (2 / Real.pi) * x * Real.sqrt u)
      (Real.sqrt (2 / Real.pi) * x * (1 / (2 * Real.sqrt s))) s :=
    hsqrt_s.const_mul (Real.sqrt (2 / Real.pi) * x)
  have hden_exp : HasDerivAt (fun u : ℝ => 2 * u * x ^ 2) (2 * 1 * x ^ 2) s :=
    ((hasDerivAt_id s).const_mul 2).mul_const (x ^ 2)
  have hexp_arg : HasDerivAt (fun u : ℝ => (-1 : ℝ) / (2 * u * x ^ 2))
      ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2) s :=
    (hasDerivAt_const s (-1 : ℝ)).fun_div hden_exp (by positivity)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-1 / (2 * u * x ^ 2)))
      (Real.exp (-1 / (2 * s * x ^ 2)) *
        ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2)) s :=
    hexp_arg.exp
  have hterm1 : HasDerivAt
      (fun u : ℝ => Real.sqrt (2 / Real.pi) * x * Real.sqrt u * Real.exp (-1 / (2 * u * x ^ 2)))
      (Real.sqrt (2 / Real.pi) * x * (1 / (2 * Real.sqrt s)) * Real.exp (-1 / (2 * s * x ^ 2)) +
        Real.sqrt (2 / Real.pi) * x * Real.sqrt s *
          (Real.exp (-1 / (2 * s * x ^ 2)) *
            ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2))) s :=
    h1.fun_mul hexp
  have hg_cont : Continuous g :=
    Real.continuous_exp.comp ((continuous_pow 2).neg.div_const 2)
  have hint_deriv : HasDerivAt (fun v : ℝ => ∫ t in (0 : ℝ)..v, g t) (g (a s)) (a s) :=
    (hg_cont.integral_hasStrictDerivAt (0 : ℝ) (a s)).hasDerivAt
  have hden_a : HasDerivAt (fun u : ℝ => x * Real.sqrt u) (x * (1 / (2 * Real.sqrt s))) s :=
    hsqrt_s.const_mul x
  have ha : HasDerivAt a
      ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) / (x * Real.sqrt s) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).fun_div hden_a (by positivity)
  have hint_comp : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..(a u), g t)
      (g (a s) * ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) /
        (x * Real.sqrt s) ^ 2)) s :=
    hint_deriv.comp s ha
  have hterm2 : HasDerivAt
      (fun u : ℝ => Real.sqrt (2 / Real.pi) *
        (Real.sqrt (2 * Real.pi) / 2 - ∫ t in (0 : ℝ)..(a u), g t))
      (Real.sqrt (2 / Real.pi) * (-(g (a s) *
        ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) /
          (x * Real.sqrt s) ^ 2)))) s :=
    (hint_comp.const_sub (Real.sqrt (2 * Real.pi) / 2)).const_mul (Real.sqrt (2 / Real.pi))
  refine ((hterm1.fun_sub hterm2).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    have hu_pos : 0 < u := hu
    rw [psi_eq_closed_form hx hu_pos]
    have ha_nn : 0 ≤ a u := by
      dsimp [a]
      positivity
    rw [show 1 / (x * Real.sqrt u) = a u from rfl, integral_Ioi_exp_neg_half_sq_eq ha_nn]
    rw [show 2 * u / Real.pi = (2 / Real.pi) * u by ring,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi) u]
    dsimp only [g]
    ring
  · have hga : g (a s) = Real.exp (-1 / (2 * s * x ^ 2)) := by
      dsimp [g, a]
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hs.le]
      congr 1
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [hga]
    unfold psiDeriv
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hsq2 : Real.sqrt 2 * (2 : ℝ)⁻¹ = (Real.sqrt 2)⁻¹ := by
      calc Real.sqrt 2 * (2 : ℝ)⁻¹
          = Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt 2)⁻¹ := by
            rw [Real.mul_self_sqrt (by norm_num)]
        _ = (Real.sqrt 2 * (Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ := by
            rw [mul_inv_rev]
            ring
        _ = (Real.sqrt 2)⁻¹ := by rw [mul_inv_cancel₀ h2ne, one_mul]
    have hmain :
        Real.sqrt (2 / Real.pi) * x * (1 / (2 * Real.sqrt s)) =
          x / Real.sqrt (2 * Real.pi * s) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) Real.pi,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) s,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
      calc (Real.sqrt 2 / Real.sqrt Real.pi) * x * (1 / (2 * Real.sqrt s))
          = (Real.sqrt 2 * (2 : ℝ)⁻¹) * (x * (Real.sqrt s)⁻¹ * (Real.sqrt Real.pi)⁻¹) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
        _ = (Real.sqrt 2)⁻¹ * (x * (Real.sqrt s)⁻¹ * (Real.sqrt Real.pi)⁻¹) := by
            rw [hsq2]
        _ = x / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt s) := by
            simp only [div_eq_mul_inv, mul_inv_rev]
            ring
    have hcancel :
        x * Real.sqrt s * ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2) +
          ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) /
            (x * Real.sqrt s) ^ 2) = 0 := by
      have hsq_xs : (x * Real.sqrt s) ^ 2 = x ^ 2 * s := by
        rw [mul_pow, Real.sq_sqrt hs.le]
      rw [hsq_xs]
      calc x * Real.sqrt s *
              ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2) +
            ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) / (x ^ 2 * s))
          = (Real.sqrt s * Real.sqrt s - s) / (2 * s ^ 2 * x * Real.sqrt s) := by
            field_simp [hsne, hx.ne', hs.ne']
            ring
        _ = 0 := by
            rw [Real.mul_self_sqrt hs.le, sub_self, zero_div]
    calc (Real.sqrt (2 / Real.pi) * x * (1 / (2 * Real.sqrt s)) * Real.exp (-1 / (2 * s * x ^ 2)) +
            Real.sqrt (2 / Real.pi) * x * Real.sqrt s *
              (Real.exp (-1 / (2 * s * x ^ 2)) *
                ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2))) -
          Real.sqrt (2 / Real.pi) *
            (-(Real.exp (-1 / (2 * s * x ^ 2)) *
              ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) /
                (x * Real.sqrt s) ^ 2)))
        = (Real.sqrt (2 / Real.pi) * x * (1 / (2 * Real.sqrt s))) * Real.exp (-1 / (2 * s * x ^ 2)) +
            Real.sqrt (2 / Real.pi) * Real.exp (-1 / (2 * s * x ^ 2)) *
              (x * Real.sqrt s *
                  ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2) +
                ((0 * (x * Real.sqrt s) - 1 * (x * (1 / (2 * Real.sqrt s)))) /
                  (x * Real.sqrt s) ^ 2)) := by ring
      _ = (x / Real.sqrt (2 * Real.pi * s)) * Real.exp (-1 / (2 * s * x ^ 2)) +
            Real.sqrt (2 / Real.pi) * Real.exp (-1 / (2 * s * x ^ 2)) * 0 := by
          rw [hmain, hcancel]
      _ = x / Real.sqrt (2 * Real.pi * s) * Real.exp (-1 / (2 * s * x ^ 2)) := by ring

lemma psi_continuousOn {x : ℝ} (hx : 0 < x) : ContinuousOn (psi x) (Set.Ici 0) := by
  intro s hs
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hs) with h0 | hpos
  · rw [← h0]
    unfold ContinuousWithinAt
    rw [psi_zero_right]
    have hlo : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Set.Ici 0] 0) (𝓝 0) :=
      tendsto_const_nhds
    have hhi : Tendsto (fun t : ℝ => x * Real.sqrt (2 / Real.pi) * Real.sqrt t)
        (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => x * Real.sqrt (2 / Real.pi) * Real.sqrt t) :=
        continuous_const.mul Real.continuous_sqrt
      have hc0 : ContinuousWithinAt
          (fun t : ℝ => x * Real.sqrt (2 / Real.pi) * Real.sqrt t) (Set.Ici 0) 0 :=
        hc.continuousWithinAt
      unfold ContinuousWithinAt at hc0
      dsimp only at hc0
      rw [Real.sqrt_zero, mul_zero] at hc0
      exact hc0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · exact Eventually.of_forall fun t => psi_nonneg x t
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact psi_le_linear hx.le (Set.mem_Ici.mp ht)
  · exact (psi_hasDerivAt hx hpos).continuousAt.continuousWithinAt

lemma psiDeriv_hasDerivAt {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    HasDerivAt (psiDeriv x) (psiDeriv2 x s) s := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt_s : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt s)) s :=
    hasDerivAt_real_sqrt hs
  have hsne_sqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hinv_sqrt : HasDerivAt (fun u : ℝ => (Real.sqrt u)⁻¹)
      (-(1 / (2 * Real.sqrt s)) / Real.sqrt s ^ 2) s :=
    hsqrt_s.fun_inv hsne_sqrt
  have hfront : HasDerivAt (fun u : ℝ => (x / Real.sqrt (2 * Real.pi)) * (Real.sqrt u)⁻¹)
      ((x / Real.sqrt (2 * Real.pi)) * (-(1 / (2 * Real.sqrt s)) / Real.sqrt s ^ 2)) s :=
    hinv_sqrt.const_mul (x / Real.sqrt (2 * Real.pi))
  have hden_exp : HasDerivAt (fun u : ℝ => 2 * u * x ^ 2) (2 * 1 * x ^ 2) s :=
    ((hasDerivAt_id s).const_mul 2).mul_const (x ^ 2)
  have hexp_arg : HasDerivAt (fun u : ℝ => (-1 : ℝ) / (2 * u * x ^ 2))
      ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2) s :=
    (hasDerivAt_const s (-1 : ℝ)).fun_div hden_exp (by positivity)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-1 / (2 * u * x ^ 2)))
      (Real.exp (-1 / (2 * s * x ^ 2)) *
        ((0 * (2 * s * x ^ 2) - (-1) * (2 * 1 * x ^ 2)) / (2 * s * x ^ 2) ^ 2)) s :=
    hexp_arg.exp
  have hprod := hfront.fun_mul hexp
  have heq : (fun u : ℝ =>
      ((x / Real.sqrt (2 * Real.pi)) * (Real.sqrt u)⁻¹) * Real.exp (-1 / (2 * u * x ^ 2))) =
      psiDeriv x := by
    ext u
    unfold psiDeriv
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) u]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  unfold psiDeriv2
  have hpow32 : s ^ ((3 : ℝ) / 2) = s * Real.sqrt s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow32, Real.sq_sqrt hs.le]
  have hsq2pi : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) hpi)).ne'
  field_simp [hsq2pi, hsne_sqrt, hx.ne', hs.ne']
  ring

lemma psiDeriv_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : 0 ≤ psiDeriv x s := by
  have _ := hs
  unfold psiDeriv
  exact mul_nonneg (div_nonneg hx (Real.sqrt_nonneg _)) (Real.exp_pos _).le

lemma psi_le_two_s_psiDeriv {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    psi x s ≤ 2 * s * psiDeriv x s := by
  rw [psi_eq_closed_form hx hs]
  have htail_nonneg :
      0 ≤ Real.sqrt (2 / Real.pi) *
        ∫ t in Set.Ioi (1 / (x * Real.sqrt s)), Real.exp (-t ^ 2 / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hle :
      Real.sqrt (2 * s / Real.pi) * x * Real.exp (-1 / (2 * s * x ^ 2)) -
          Real.sqrt (2 / Real.pi) *
            ∫ t in Set.Ioi (1 / (x * Real.sqrt s)), Real.exp (-t ^ 2 / 2) ≤
        Real.sqrt (2 * s / Real.pi) * x * Real.exp (-1 / (2 * s * x ^ 2)) := by
    linarith
  refine hle.trans_eq ?_
  unfold psiDeriv
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hsne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  rw [Real.sqrt_div (by positivity) Real.pi,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) s,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) s,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]
  calc Real.sqrt 2 * Real.sqrt s / Real.sqrt Real.pi * x * Real.exp (-1 / (2 * s * x ^ 2))
      = ((Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt s * Real.sqrt s) * x /
          (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt s)) *
            Real.exp (-1 / (2 * s * x ^ 2)) := by
        field_simp [h2ne, hpine, hsne]
    _ = 2 * s * (x / (Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt s) *
          Real.exp (-1 / (2 * s * x ^ 2))) := by
        rw [Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt hs.le]
        ring

end KomlosConjecture.Init.PsiFunction

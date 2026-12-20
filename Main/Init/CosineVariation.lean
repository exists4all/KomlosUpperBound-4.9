import Main.Foundation.InnerProduct
import Main.Init.PsiFunction
import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Init.GaussianMixtureND
import Main.Analysis.Operators
import Main.Analysis.Variation
import Main.Init.CosineND
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.CosineVariation

open MeasureTheory Filter
open scoped Topology
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Init.PsiFunction
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Init.GaussianMixture1D
open KomlosConjecture.Init.GaussianMixtureND
open KomlosConjecture.Analysis.Operators
open KomlosConjecture.Analysis.Variation
open KomlosConjecture.Init.CosineND

private lemma mul_max_zero_eq {c x : ℝ} (hc : 0 ≤ c) : c * max x 0 = max (c * x) 0 := by
  rcases le_total x 0 with hx | hx
  · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx
    rw [max_eq_right hx, mul_zero, max_eq_right hcx]
  · have hcx : 0 ≤ c * x := mul_nonneg hc hx
    rw [max_eq_left hx, max_eq_left hcx]

private lemma prodCosineDeriv_eq_zero_of_notMem_tsupport {d : ℕ} (w : Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∉ tsupport (prodCosine (d := d))) :
    prodCosineDeriv w y = 0 := by
  by_cases hopen : y ∈ openPiCube d
  · have hcos : prodCosine y = 0 :=
      Function.notMem_support.mp fun hsup => hy (subset_tsupport _ hsup)
    rw [prodCosineDeriv_eq_tanLinSum w hopen, hcos, mul_zero]
  · exact prodCosineDeriv_eq_zero_of_not_mem_openPiCube w hopen

private lemma exists_bound_of_continuous_vanishing {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) {φ : (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hsupp : ∀ z ∉ K, φ z = 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, |φ z| ≤ M := by
  by_cases hne : K.Nonempty
  · obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne hφ.abs.continuousOn
    have hz₀' : ∀ z ∈ K, |φ z| ≤ |φ z₀| := Filter.eventually_principal.mp hz₀
    refine ⟨|φ z₀|, abs_nonneg _, fun z => ?_⟩
    by_cases hz : z ∈ K
    · exact hz₀' z hz
    · rw [hsupp z hz, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun z => ?_⟩
    have hz : z ∉ K := fun hmem => hne ⟨z, hmem⟩
    rw [hsupp z hz, abs_zero]

private lemma integrable_max_prodCosineDeriv_sub {d : ℕ} (r : ℝ) (w : Fin d → ℝ) :
    Integrable (fun y : Fin d → ℝ => max (prodCosineDeriv w y - r * prodCosine y) 0) := by
  have hcont : Continuous (fun y : Fin d → ℝ => max (prodCosineDeriv w y - r * prodCosine y) 0) :=
    ((prodCosineDeriv_continuous w).sub (continuous_const.mul prodCosine_continuous)).max
      continuous_const
  have hsupp : HasCompactSupport
      (fun y : Fin d → ℝ => max (prodCosineDeriv w y - r * prodCosine y) 0) := by
    refine HasCompactSupport.intro prodCosine_hasCompactSupport.isCompact fun y hy => ?_
    have hcos : prodCosine y = 0 :=
      Function.notMem_support.mp fun hsup => hy (subset_tsupport _ hsup)
    have hderiv : prodCosineDeriv w y = 0 :=
      prodCosineDeriv_eq_zero_of_notMem_tsupport w hy
    rw [hcos, hderiv, mul_zero, sub_zero, max_self]
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma psi_continuous {x : ℝ} (hx : 0 < x) : Continuous (psi x) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h_ev : psi x =ᶠ[nhds s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
      unfold psi
      rw [ite_eq_right (not_lt.mpr (le_of_lt ht))]
    have hs0 : psi x s = 0 := by
      unfold psi
      rw [ite_eq_right (not_lt.mpr hs.le)]
    rw [ContinuousAt, hs0]
    exact tendsto_const_nhds.congr' h_ev.symm
  · unfold ContinuousAt
    rw [psi_zero_right]
    have hhi_cont : Continuous (fun t : ℝ => x * Real.sqrt (2 / Real.pi) * Real.sqrt (max t 0)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
    have hhi : Filter.Tendsto (fun t : ℝ => x * Real.sqrt (2 / Real.pi) * Real.sqrt (max t 0))
        (nhds 0) (nhds 0) := by
      have h0 := hhi_cont.continuousAt (x := (0 : ℝ))
      unfold ContinuousAt at h0
      dsimp only at h0
      rwa [max_self, Real.sqrt_zero, mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun t => psi_nonneg x t)
      (Filter.Eventually.of_forall fun t => ?_)
    rcases le_total t 0 with ht | ht
    · unfold psi
      rw [ite_eq_right (not_lt.mpr ht), max_eq_right ht, Real.sqrt_zero, mul_zero]
    · rw [max_eq_left ht]
      exact psi_le_linear hx.le ht
  · exact (psi_hasDerivAt hx hs).continuousAt

lemma oneSidedVar_prodCosine {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ) :
    oneSidedVar r w (prodCosine (d := d)) =
      ∫ y : Fin d → ℝ, max (prodCosineDeriv w y - r * prodCosine y) 0 := by
  let h : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hh_pos : ∀ k, 0 < h k := fun k => by dsimp only [h]; positivity
  have hh_le_one : ∀ k, h k ≤ 1 := fun k => by
    dsimp only [h]
    exact (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hh_lim : Filter.Tendsto h Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    refine ⟨M, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)]
    have hdiv_le : h n ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact lt_of_le_of_lt hdiv_le hM
  have hh_within : Filter.Tendsto h Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh_lim
      (Filter.Eventually.of_forall hh_pos)
  have h_fd : Filter.Tendsto
      (fun k => forwardDiff r w (prodCosine (d := d)) (h k) / expQuot r (h k))
      Filter.atTop (nhds (oneSidedVar r w (prodCosine (d := d)))) :=
    (forwardDiff_div_expQuot_tendsto hr w prodCosine_admissible).comp hh_within
  have h_eq : Filter.Tendsto (fun k => expQuot r (h k) / h k) Filter.atTop (nhds 1) :=
    (expQuot_div_tendsto_one hr).comp hh_within
  have h_prod : Filter.Tendsto
      (fun k => (forwardDiff r w (prodCosine (d := d)) (h k) / expQuot r (h k)) *
        (expQuot r (h k) / h k))
      Filter.atTop (nhds (oneSidedVar r w (prodCosine (d := d)) * 1)) :=
    h_fd.mul h_eq
  rw [mul_one] at h_prod
  let G : ℕ → (Fin d → ℝ) → ℝ := fun k y =>
    max ((Real.exp (-r * h k) * prodCosine (y + h k • w) - prodCosine y) / h k) 0
  have h_lhs : Filter.Tendsto (fun k => ∫ y : Fin d → ℝ, G k y) Filter.atTop
      (nhds (oneSidedVar r w (prodCosine (d := d)))) := by
    refine h_prod.congr fun k => ?_
    have hexp_ne : expQuot r (h k) ≠ 0 := (expQuot_pos hr (hh_pos k)).ne'
    calc (forwardDiff r w (prodCosine (d := d)) (h k) / expQuot r (h k)) *
            (expQuot r (h k) / h k)
        = (expQuot r (h k) / expQuot r (h k)) *
            (forwardDiff r w (prodCosine (d := d)) (h k) / h k) := by ring
      _ = 1 * (forwardDiff r w (prodCosine (d := d)) (h k) / h k) := by
          rw [div_self hexp_ne]
      _ = (h k)⁻¹ * forwardDiff r w (prodCosine (d := d)) (h k) := by
          rw [one_mul, div_eq_inv_mul]
      _ = ∫ y : Fin d → ℝ, (h k)⁻¹ *
            max (Real.exp (-r * h k) * prodCosine (y + h k • w) - prodCosine y) 0 := by
          unfold forwardDiff
          rw [← integral_const_mul]
      _ = ∫ y : Fin d → ℝ, G k y := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only [G]
          rw [mul_max_zero_eq (inv_nonneg.mpr (hh_pos k).le), ← div_eq_inv_mul]
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) volume := fun k => by
    have hG_cont : Continuous (G k) :=
      (((continuous_const.mul (prodCosine_continuous.comp
        (continuous_id.add continuous_const))).sub prodCosine_continuous).div_const (h k)).max
        continuous_const
    exact hG_cont.aestronglyMeasurable
  let K : Set (Fin d → ℝ) := tsupport (prodCosine (d := d))
  have hK : IsCompact K := prodCosine_hasCompactSupport.isCompact
  let K_big : Set (Fin d → ℝ) :=
    Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-1 : ℝ) 1)
  have hK_big : IsCompact K_big := isCompact_dilate_support 1 w hK
  obtain ⟨M_p, hMp_nn, hMp⟩ := exists_bound_of_continuous_vanishing hK prodCosine_continuous
    fun z hz => Function.notMem_support.mp fun hsup => hz (subset_tsupport _ hsup)
  obtain ⟨M_d, hMd_nn, hMd⟩ := exists_bound_of_continuous_vanishing hK (prodCosineDeriv_continuous w)
    fun z hz => prodCosineDeriv_eq_zero_of_notMem_tsupport w hz
  let C : ℝ := M_d + r * M_p
  have hC_nn : 0 ≤ C := by positivity
  let bound : (Fin d → ℝ) → ℝ := K_big.indicator (fun _ => C)
  have h_bound_int : Integrable bound volume :=
    (continuousOn_const.integrableOn_compact hK_big).integrable_indicator
      hK_big.isClosed.measurableSet
  have h_bound : ∀ k y, ‖G k y‖ ≤ bound y := by
    intro k y
    dsimp only [bound]
    by_cases hy : y ∈ K_big
    · rw [Set.indicator_of_mem hy]
      let t : ℝ := h k
      have ht_pos : 0 < t := hh_pos k
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have hg_cont : ContinuousOn (fun s : ℝ => prodCosine (y + s • w)) (Set.Icc 0 t) :=
        (prodCosine_continuous.comp (continuous_const.add
          (continuous_id.smul continuous_const))).continuousOn
      have hg_deriv : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt (fun u : ℝ => prodCosine (y + u • w)) (prodCosineDeriv w (y + s • w)) s :=
        fun s _ => prodCosine_ray_hasDerivAt w y s
      obtain ⟨c₁, _, hc₁⟩ := exists_hasDerivAt_eq_slope
        (fun u : ℝ => prodCosine (y + u • w))
        (fun s : ℝ => prodCosineDeriv w (y + s • w))
        ht_pos hg_cont hg_deriv
      have h_slope₁ : (prodCosine (y + t • w) - prodCosine y) / t =
          prodCosineDeriv w (y + c₁ • w) := by
        rw [hc₁, zero_smul, add_zero, sub_zero]
      have h_bd₁ : |(prodCosine (y + t • w) - prodCosine y) / t| ≤ M_d := by
        rw [h_slope₁]
        exact hMd (y + c₁ • w)
      have he_cont : ContinuousOn (fun s : ℝ => Real.exp (-r * s)) (Set.Icc 0 t) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have he_deriv : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt (fun u : ℝ => Real.exp (-r * u)) (-r * Real.exp (-r * s)) s := by
        intro s _
        have h_aff : HasDerivAt (fun u : ℝ => -r * u) (-r) s := by
          have h0 := (hasDerivAt_id s).const_mul (-r)
          rwa [mul_one] at h0
        refine h_aff.exp.congr_deriv ?_
        ring
      obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_slope
        (fun u : ℝ => Real.exp (-r * u))
        (fun s : ℝ => -r * Real.exp (-r * s))
        ht_pos he_cont he_deriv
      have h_slope₂ : (Real.exp (-r * t) - 1) / t = -r * Real.exp (-r * c₂) := by
        rw [hc₂, mul_zero, Real.exp_zero, sub_zero]
      have h_exp_c₂ : Real.exp (-r * c₂) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hc₂_mem.1])
      have h_bd₂ : |(Real.exp (-r * t) - 1) / t| ≤ r := by
        rw [h_slope₂, abs_mul, abs_neg, abs_of_pos hr, abs_of_pos (Real.exp_pos _)]
        calc r * Real.exp (-r * c₂) ≤ r * 1 := mul_le_mul_of_nonneg_left h_exp_c₂ hr.le
          _ = r := mul_one r
      have h_exp_t : Real.exp (-r * t) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [ht_pos])
      have hQ_eq : (Real.exp (-r * t) * prodCosine (y + t • w) - prodCosine y) / t =
          Real.exp (-r * t) * ((prodCosine (y + t • w) - prodCosine y) / t) +
            ((Real.exp (-r * t) - 1) / t) * prodCosine y := by
        field_simp [ht_ne]
        ring
      have hQ_abs : |(Real.exp (-r * t) * prodCosine (y + t • w) - prodCosine y) / t| ≤ C := by
        rw [hQ_eq]
        calc |Real.exp (-r * t) * ((prodCosine (y + t • w) - prodCosine y) / t) +
                ((Real.exp (-r * t) - 1) / t) * prodCosine y|
            ≤ |Real.exp (-r * t) * ((prodCosine (y + t • w) - prodCosine y) / t)| +
                |((Real.exp (-r * t) - 1) / t) * prodCosine y| := abs_add_le _ _
          _ = Real.exp (-r * t) * |(prodCosine (y + t • w) - prodCosine y) / t| +
                |(Real.exp (-r * t) - 1) / t| * |prodCosine y| := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          _ ≤ 1 * M_d + r * M_p :=
              add_le_add
                (mul_le_mul h_exp_t h_bd₁ (abs_nonneg _) zero_le_one)
                (mul_le_mul h_bd₂ (hMp y) (abs_nonneg _) hr.le)
          _ = C := by dsimp only [C]; ring
      have hG_nn : 0 ≤ G k y := le_max_right _ _
      have hG_le : G k y ≤ C :=
        max_le (le_trans (le_abs_self _) hQ_abs) hC_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hG_nn]
      exact hG_le
    · have hyK : y ∉ K := fun hmem =>
        hy (Set.mem_image2.mpr ⟨y, hmem, 0, ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩, add_zero y⟩)
      have hywK : y + h k • w ∉ K := by
        intro hmem
        apply hy
        refine Set.mem_image2.mpr ⟨y + h k • w, hmem, (-h k) • w,
          ⟨h k, ⟨by linarith [hh_pos k], hh_le_one k⟩, rfl⟩, ?_⟩
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      have hcy : prodCosine y = 0 :=
        Function.notMem_support.mp fun hsup => hyK (subset_tsupport _ hsup)
      have hcyw : prodCosine (y + h k • w) = 0 :=
        Function.notMem_support.mp fun hsup => hywK (subset_tsupport _ hsup)
      have hG0 : G k y = 0 := by
        dsimp only [G]
        rw [hcyw, hcy, mul_zero, sub_zero, zero_div, max_self]
      rw [Set.indicator_of_notMem hy, hG0, norm_zero]
  have h_pt_lim : ∀ y : Fin d → ℝ,
      Filter.Tendsto (fun k => G k y) Filter.atTop
        (nhds (max (prodCosineDeriv w y - r * prodCosine y) 0)) := by
    intro y
    have h_exp_lim : Filter.Tendsto (fun k => Real.exp (-r * h k)) Filter.atTop (nhds 1) := by
      have hmul : Filter.Tendsto (fun k => -r * h k) Filter.atTop (nhds (-r * 0)) :=
        tendsto_const_nhds.mul hh_lim
      rw [mul_zero] at hmul
      have hexp : Filter.Tendsto (fun k => Real.exp (-r * h k)) Filter.atTop (nhds (Real.exp 0)) :=
        Real.continuous_exp.continuousAt.tendsto.comp hmul
      rwa [Real.exp_zero] at hexp
    have h_ray0 : HasDerivAt (fun t : ℝ => prodCosine (y + t • w)) (prodCosineDeriv w y) 0 := by
      have h0 := prodCosine_ray_hasDerivAt w y 0
      rwa [zero_smul, add_zero] at h0
    have h_cos_slope : Filter.Tendsto
        (fun k => (prodCosine (y + h k • w) - prodCosine y) / h k)
        Filter.atTop (nhds (prodCosineDeriv w y)) := by
      refine (h_ray0.tendsto_slope_zero_right.comp hh_within).congr fun k => ?_
      dsimp only [Function.comp_def]
      rw [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul]
    have h_exp0 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (-r) 0 := by
      have h_aff : HasDerivAt (fun t : ℝ => -r * t) (-r) 0 := by
        have h0 := (hasDerivAt_id (0 : ℝ)).const_mul (-r)
        rwa [mul_one] at h0
      have h_exp := h_aff.exp
      rwa [mul_zero, Real.exp_zero, one_mul] at h_exp
    have h_exp_slope : Filter.Tendsto
        (fun k => (Real.exp (-r * h k) - 1) / h k)
        Filter.atTop (nhds (-r)) := by
      refine (h_exp0.tendsto_slope_zero_right.comp hh_within).congr fun k => ?_
      dsimp only [Function.comp_def]
      rw [zero_add, mul_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]
    have hQ_lim : Filter.Tendsto
        (fun k => (Real.exp (-r * h k) * prodCosine (y + h k • w) - prodCosine y) / h k)
        Filter.atTop (nhds (prodCosineDeriv w y - r * prodCosine y)) := by
      have h_comb :=
        (h_exp_lim.mul h_cos_slope).add (h_exp_slope.mul (tendsto_const_nhds (x := prodCosine y)))
      rw [one_mul, neg_mul, ← sub_eq_add_neg] at h_comb
      refine h_comb.congr fun k => ?_
      have ht_ne : h k ≠ 0 := (hh_pos k).ne'
      field_simp [ht_ne]
      ring
    have h_max_cont : Continuous (fun z : ℝ => max z 0) := continuous_id.max continuous_const
    exact h_max_cont.continuousAt.tendsto.comp hQ_lim
  have h_rhs : Filter.Tendsto (fun k => ∫ y : Fin d → ℝ, G k y) Filter.atTop
      (nhds (∫ y : Fin d → ℝ, max (prodCosineDeriv w y - r * prodCosine y) 0)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence bound
      hG_meas h_bound_int (fun k => Filter.Eventually.of_forall (h_bound k))
      (Filter.Eventually.of_forall h_pt_lim)
  exact tendsto_nhds_unique h_lhs h_rhs

section

open Classical

lemma symmVar_prodCosine {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ) :
    symmVar r w (prodCosine (d := d)) =
      ∫ y : Fin d → ℝ, (if y ∈ openPiCube d then max (|tanLinSum w y| - r) 0 else 0) * prodCosine y := by
  unfold symmVar
  rw [oneSidedVar_prodCosine hr w, oneSidedVar_prodCosine hr (-w),
    ← integral_add (integrable_max_prodCosineDeriv_sub r w)
      (integrable_max_prodCosineDeriv_sub r (-w))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  have hderiv_neg : prodCosineDeriv (-w) y = -prodCosineDeriv w y := by
    unfold prodCosineDeriv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply]
    ring
  have hmax_sum :
      max (prodCosineDeriv w y - r * prodCosine y) 0 +
          max (prodCosineDeriv (-w) y - r * prodCosine y) 0 =
        max (|prodCosineDeriv w y| - r * prodCosine y) 0 := by
    rw [hderiv_neg]
    have hb : 0 ≤ r * prodCosine y := mul_nonneg hr.le (prodCosine_nonneg y)
    rcases le_total (prodCosineDeriv w y) 0 with ha | ha
    · have h1 : prodCosineDeriv w y - r * prodCosine y ≤ 0 := by linarith
      rw [max_eq_right h1, zero_add, abs_of_nonpos ha]
    · have h1 : -prodCosineDeriv w y - r * prodCosine y ≤ 0 := by linarith
      rw [max_eq_right h1, add_zero, abs_of_nonneg ha]
  rw [hmax_sum]
  by_cases hy : y ∈ openPiCube d
  · rw [ite_eq_left hy, prodCosineDeriv_eq_tanLinSum w hy, abs_mul,
      abs_of_nonneg (prodCosine_nonneg y)]
    have hfac : |tanLinSum w y| * prodCosine y - r * prodCosine y =
        (|tanLinSum w y| - r) * prodCosine y := by ring
    rw [hfac, mul_comm (|tanLinSum w y| - r) (prodCosine y),
      ← mul_max_zero_eq (prodCosine_nonneg y), mul_comm]
  · rw [ite_eq_right hy, prodCosineDeriv_eq_zero_of_not_mem_openPiCube w hy,
      prodCosine_eq_zero_of_not_mem_openPiCube hy, abs_zero, mul_zero, sub_zero, max_self, zero_mul]

lemma xGrid_mul_symmVar_prodCosine {d : ℕ} (j : Fin M_grid) (w : Fin d → ℝ) :
    xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d)) =
      ∫ u in posOrthant d, psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u := by
  have hx : 0 < xGrid j.succ := xGrid_succ_pos j
  have hr : 0 < rGrid j := rGrid_pos j
  have hr_eq : rGrid j = 1 / xGrid j.succ := rGrid_eq j
  let h : ℝ → ℝ := fun s => max (xGrid j.succ * |s| - 1) 0
  have hh_meas : Measurable h :=
    (((continuous_const.mul continuous_abs).sub continuous_const).max continuous_const).measurable
  have hh_nonneg : ∀ s, 0 ≤ h s := fun _ => le_max_right _ _
  have hC : ∀ s, h s ≤ xGrid j.succ * (1 + |s|) := fun s =>
    max_le (by rw [mul_add, mul_one]; linarith [hx.le]) (by positivity)
  have h_pt : ∀ y : Fin d → ℝ,
      xGrid j.succ * ((if y ∈ openPiCube d then max (|tanLinSum w y| - rGrid j) 0 else 0) *
        prodCosine y) =
      (if y ∈ openPiCube d then h (tanLinSum w y) else 0) * prodCosine y := by
    intro y
    by_cases hy : y ∈ openPiCube d
    · rw [ite_eq_left hy, ite_eq_left hy, ← mul_assoc, mul_max_zero_eq hx.le]
      have h_lin : xGrid j.succ * (|tanLinSum w y| - rGrid j) =
          xGrid j.succ * |tanLinSum w y| - 1 := by
        rw [hr_eq, mul_sub, mul_one_div_cancel hx.ne']
      rw [h_lin]
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul, mul_zero]
  calc xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d))
      = xGrid j.succ * ∫ y : Fin d → ℝ,
          (if y ∈ openPiCube d then max (|tanLinSum w y| - rGrid j) 0 else 0) * prodCosine y := by
        rw [symmVar_prodCosine hr w]
    _ = ∫ y : Fin d → ℝ,
          xGrid j.succ * ((if y ∈ openPiCube d then max (|tanLinSum w y| - rGrid j) 0 else 0) *
            prodCosine y) := (integral_const_mul _ _).symm
    _ = ∫ y : Fin d → ℝ, (if y ∈ openPiCube d then h (tanLinSum w y) else 0) * prodCosine y := by
        refine integral_congr_ae (Filter.Eventually.of_forall h_pt)
    _ = ∫ u in posOrthant d,
          (∫ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * stdGaussPdf z) * prodChi2_3Pdf u :=
        (integral_prodCosine_tanLinSum w hh_meas hh_nonneg hC).2
    _ = ∫ u in posOrthant d, psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u := by
        refine setIntegral_congr_fun (measurableSet_posOrthant d) fun u hu => ?_
        congr 1
        have hv_nn : 0 ≤ scaleVar w u := by
          unfold scaleVar
          exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hu i).le
        by_cases hv : 0 < scaleVar w u
        · unfold psi
          rw [ite_eq_left hv]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only [h]
          have hgauss : stdGaussPdf z = gaussDensity z := by
            unfold stdGaussPdf gaussDensity
            ring
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg (scaleVar w u)), ← mul_assoc, hgauss]
        · have hv0 : scaleVar w u = 0 := le_antisymm (not_lt.mp hv) hv_nn
          rw [hv0, psi_zero_right]
          have hz0 : (fun z : ℝ => h (Real.sqrt 0 * z) * stdGaussPdf z) = fun _ => 0 := by
            ext z
            dsimp only [h]
            rw [Real.sqrt_zero, zero_mul, abs_zero, mul_zero, zero_sub,
              max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), zero_mul]
          rw [hz0, integral_zero]

end

lemma integrableOn_psi_scaleVar_prodChi2_3 {d : ℕ} (j : Fin M_grid) (w : Fin d → ℝ) :
    IntegrableOn (fun u : Fin d → ℝ => psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u)
      (posOrthant d) := by
  have hx : 0 < xGrid j.succ := xGrid_succ_pos j
  have h_chi : Integrable (prodChi2_3Pdf (d := d)) (volume.restrict (posOrthant d)) :=
    Integrable.of_integral_ne_zero (by rw [prodChi2_3_integral_eq_one d]; exact one_ne_zero)
  have h_scale : Integrable (fun u : Fin d → ℝ => scaleVar w u * prodChi2_3Pdf u)
      (volume.restrict (posOrthant d)) :=
    prodChi2_3_scaleVar_integrable w
  have h_dom : Integrable
      (fun u : Fin d → ℝ => xGrid j.succ * (prodChi2_3Pdf u + scaleVar w u * prodChi2_3Pdf u))
      (volume.restrict (posOrthant d)) :=
    (h_chi.add h_scale).const_mul (xGrid j.succ)
  have h_meas : Measurable
      (fun u : Fin d → ℝ => psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u) :=
    ((psi_continuous hx).measurable.comp (measurable_scaleVar w)).mul measurable_prodChi2_3Pdf
  refine h_dom.mono' h_meas.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun u hu => ?_)
  have hv_nn : 0 ≤ scaleVar w u := by
    unfold scaleVar
    exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hu i).le
  have h_nn : 0 ≤ psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u :=
    mul_nonneg (psi_nonneg _ _) (prodChi2_3Pdf_nonneg u)
  rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
  have h_psi_le : psi (xGrid j.succ) (scaleVar w u) ≤ xGrid j.succ * (1 + scaleVar w u) :=
    psi_le_mul_one_add hx.le hv_nn
  calc psi (xGrid j.succ) (scaleVar w u) * prodChi2_3Pdf u
      ≤ (xGrid j.succ * (1 + scaleVar w u)) * prodChi2_3Pdf u :=
        mul_le_mul_of_nonneg_right h_psi_le (prodChi2_3Pdf_nonneg u)
    _ = xGrid j.succ * (prodChi2_3Pdf u + scaleVar w u * prodChi2_3Pdf u) := by ring

end KomlosConjecture.Init.CosineVariation

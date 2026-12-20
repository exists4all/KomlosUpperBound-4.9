import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Grid.ProfileTable
import Main.Profile.WeightedErosion
import Main.Profile.MatchedDilation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Propagation.Intertwining

open MeasureTheory
open scoped Pointwise
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Profile.WeightedErosion
open KomlosConjecture.Profile.MatchedDilation

lemma matchedDilateOn_intertwine_weightedErode {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) (u u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    matchedDilateOn P i w u (weightedErode P v u' f) y ≤
      weightedErode P v u' (matchedDilateOn P i w u f) y := by
  have hle_s : ∀ s ∈ erodeBox P u',
      matchedDilateOn P i w u (weightedErode P v u' f) y ≤
        Real.exp (-u') * (Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
          matchedDilateOn P i w u f (y + (∑ j : Fin M_grid, s j) • v)) := by
    intro s hs
    let c : ℝ := Real.exp (-u') * Real.exp (∑ j : Fin M_grid, rGrid j * |s j|)
    have hc : 0 ≤ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    let z : Fin d → ℝ := (∑ j : Fin M_grid, s j) • v
    have hf_le : ∀ x : Fin d → ℝ, weightedErode P v u' f x ≤ c * f (x + z) := fun x =>
      weightedErode_le_box_term P v u' hf.continuous (admissible_nonneg hf) x hs
    have hwe_adm : Admissible (weightedErode P v u' f) := admissible_weightedErode P v u' hf
    have hfz_adm : Admissible (fun x => c * f (x + z)) :=
      admissible_smul hc (admissible_translate z hf)
    have h1 : matchedDilateOn P i w u (weightedErode P v u' f) y ≤
        matchedDilateOn P i w u (fun x => c * f (x + z)) y :=
      matchedDilateOn_mono P i w u (admissible_nonneg hwe_adm) hfz_adm.continuous
        hwe_adm.continuous hf_le y
    have h2 : matchedDilateOn P i w u (fun x => c * f (x + z)) y =
        c * matchedDilateOn P i w u f (y + z) := by
      have htz_adm : Admissible (fun x => f (x + z)) := admissible_translate z hf
      rw [matchedDilateOn_smul P i w u hc htz_adm.continuous (admissible_nonneg htz_adm) y,
        matchedDilateOn_translate P i w u z f y]
    calc
      matchedDilateOn P i w u (weightedErode P v u' f) y
        ≤ c * matchedDilateOn P i w u f (y + z) := h1.trans_eq h2
      _ = Real.exp (-u') * (Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
            matchedDilateOn P i w u f (y + (∑ j : Fin M_grid, s j) • v)) := by
          dsimp only [c, z]
          ring
  have hg_adm : Admissible (matchedDilateOn P i w u f) := admissible_matchedDilateOn P i w u hf
  rw [weightedErode_eq_sInf_box P v u' hg_adm.continuous (admissible_nonneg hg_adm) y]
  have hexp_pos : 0 < Real.exp (-u') := Real.exp_pos (-u')
  have hdiv :
      matchedDilateOn P i w u (weightedErode P v u' f) y / Real.exp (-u') ≤
        sInf ((fun s : Fin M_grid → ℝ =>
          Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
            matchedDilateOn P i w u f (y + (∑ j : Fin M_grid, s j) • v)) '' erodeBox P u') := by
    refine le_csInf ((erodeBox_nonempty P u').image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [div_le_iff₀ hexp_pos, mul_comm _ (Real.exp (-u'))]
    exact hle_s s hs
  rw [div_le_iff₀ hexp_pos, mul_comm _ (Real.exp (-u'))] at hdiv
  exact hdiv

lemma matchedDilate_intertwine_weightedErode {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    (u u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    matchedDilate P w u (weightedErode P v u' f) y ≤
      weightedErode P v u' (matchedDilate P w u f) y :=
  matchedDilateOn_intertwine_weightedErode P (timeIntervalIdx u) w v u u' hf y

lemma endpoint_intertwine_weightedErode {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    (u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    weightedErode P w 8 (weightedErode P v u' f) y ≤
      weightedErode P v u' (weightedErode P w 8 f) y := by
  have hle_s : ∀ s ∈ erodeBox P u',
      weightedErode P w 8 (weightedErode P v u' f) y ≤
        Real.exp (-u') * (Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
          weightedErode P w 8 f (y + (∑ j : Fin M_grid, s j) • v)) := by
    intro s hs
    let c : ℝ := Real.exp (-u') * Real.exp (∑ j : Fin M_grid, rGrid j * |s j|)
    have hc : 0 ≤ c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    let z : Fin d → ℝ := (∑ j : Fin M_grid, s j) • v
    have hf_le : ∀ x : Fin d → ℝ, weightedErode P v u' f x ≤ c * f (x + z) := fun x =>
      weightedErode_le_box_term P v u' hf.continuous (admissible_nonneg hf) x hs
    have hwe_adm : Admissible (weightedErode P v u' f) := admissible_weightedErode P v u' hf
    have h1 : weightedErode P w 8 (weightedErode P v u' f) y ≤
        weightedErode P w 8 (fun x => c * f (x + z)) y :=
      weightedErode_mono P w 8 (admissible_nonneg hwe_adm) hf_le y
    have h2 : weightedErode P w 8 (fun x => c * f (x + z)) y =
        c * weightedErode P w 8 f (y + z) := by
      rw [weightedErode_smul P w 8 hc (fun x => f (x + z)) y,
        weightedErode_translate P w 8 z f y]
    calc
      weightedErode P w 8 (weightedErode P v u' f) y
        ≤ c * weightedErode P w 8 f (y + z) := h1.trans_eq h2
      _ = Real.exp (-u') * (Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
            weightedErode P w 8 f (y + (∑ j : Fin M_grid, s j) • v)) := by
          dsimp only [c, z]
          ring
  have hg_adm : Admissible (weightedErode P w 8 f) := admissible_weightedErode P w 8 hf
  rw [weightedErode_eq_sInf_box P v u' hg_adm.continuous (admissible_nonneg hg_adm) y]
  have hexp_pos : 0 < Real.exp (-u') := Real.exp_pos (-u')
  have hdiv :
      weightedErode P w 8 (weightedErode P v u' f) y / Real.exp (-u') ≤
        sInf ((fun s : Fin M_grid → ℝ =>
          Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
            weightedErode P w 8 f (y + (∑ j : Fin M_grid, s j) • v)) '' erodeBox P u') := by
    refine le_csInf ((erodeBox_nonempty P u').image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [div_le_iff₀ hexp_pos, mul_comm _ (Real.exp (-u'))]
    exact hle_s s hs
  rw [div_le_iff₀ hexp_pos, mul_comm _ (Real.exp (-u'))] at hdiv
  exact hdiv

lemma mass_matchedDilateOn_intertwine {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) (u u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (matchedDilateOn P i w u (weightedErode P v u' f)) ≤
      erosionMass P v (matchedDilateOn P i w u f) u' := by
  have hL_int : Integrable (matchedDilateOn P i w u (weightedErode P v u' f)) :=
    admissible_integrable (admissible_matchedDilateOn P i w u (admissible_weightedErode P v u' hf))
  have hR_int : Integrable (weightedErode P v u' (matchedDilateOn P i w u f)) :=
    admissible_integrable (admissible_weightedErode P v u' (admissible_matchedDilateOn P i w u hf))
  exact integral_mono hL_int hR_int (matchedDilateOn_intertwine_weightedErode P i w v u u' hf)

lemma mass_matchedDilate_intertwine {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    (u u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (matchedDilate P w u (weightedErode P v u' f)) ≤
      erosionMass P v (matchedDilate P w u f) u' :=
  mass_matchedDilateOn_intertwine P (timeIntervalIdx u) w v u u' hf

lemma mass_endpoint_intertwine {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    (u' : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    erosionMass P w (weightedErode P v u' f) 8 ≤
      erosionMass P v (weightedErode P w 8 f) u' := by
  have hL_int : Integrable (weightedErode P w 8 (weightedErode P v u' f)) :=
    admissible_integrable (admissible_weightedErode P w 8 (admissible_weightedErode P v u' hf))
  have hR_int : Integrable (weightedErode P v u' (weightedErode P w 8 f)) :=
    admissible_integrable (admissible_weightedErode P v u' (admissible_weightedErode P w 8 hf))
  exact integral_mono hL_int hR_int (endpoint_intertwine_weightedErode P w v u' hf)

private lemma isCompact_matchedDilate_support {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K) :
    IsCompact (K + (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)) := by
  let L : Set (Fin d → ℝ) := (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)
  have hL : IsCompact L := isCompact_Icc.image (continuous_neg.smul continuous_const)
  have heq : K + L = (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) '' (K ×ˢ L) := by
    ext z
    rw [Set.mem_add]
    simp only [Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨x, hx, v, hv, rfl⟩
      exact ⟨x, v, ⟨hx, hv⟩, rfl⟩
    · rintro ⟨x, v, ⟨hx, hv⟩, rfl⟩
      exact ⟨x, hx, v, hv, rfl⟩
  rw [heq]
  exact (hK.prod hL).image continuous_add

set_option linter.unusedVariables false in
lemma weightedErode_matchedDilateOn_joint_tendstoUniformly {d : ℕ} (P : ProfileData)
    (i : Fin N_grid) (w v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f)
    (u₀ : ℝ) {u'₀ : ℝ} (hu'₀ : u'₀ ∈ Set.Icc (0 : ℝ) 8) :
    TendstoUniformly (fun p : ℝ × ℝ => fun y => weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y)
      (weightedErode P v u'₀ (matchedDilateOn P i w u₀ f))
      (nhds u₀ ×ˢ nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let C : ℝ := Real.exp (∑ j : Fin M_grid, rGrid j * P.aFun j 8)
  have hC_pos : 0 < C := Real.exp_pos _
  let δ : ℝ := ε / (3 * C)
  have hδ : 0 < δ := by positivity
  have hu_ev : ∀ᶠ u : ℝ in nhds u₀, ∀ y : Fin d → ℝ,
      dist (matchedDilateOn P i w u₀ f y) (matchedDilateOn P i w u f y) < δ :=
    (Metric.tendstoUniformly_iff.mp (matchedDilateOn_tendstoUniformly P i w hf u₀)) δ hδ
  have hg₀_adm : Admissible (matchedDilateOn P i w u₀ f) :=
    admissible_matchedDilateOn P i w u₀ hf
  have hu'_nhds : ∀ᶠ u' : ℝ in nhds u'₀, ∀ y : Fin d → ℝ,
      dist (weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y)
        (weightedErode P v u' (matchedDilateOn P i w u₀ f) y) < ε / 2 :=
    (Metric.tendstoUniformly_iff.mp (weightedErode_tendstoUniformly P v hg₀_adm u'₀))
      (ε / 2) (half_pos hε)
  have hu'_ev : ∀ᶠ u' : ℝ in nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8), ∀ y : Fin d → ℝ,
      dist (weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y)
        (weightedErode P v u' (matchedDilateOn P i w u₀ f) y) < ε / 2 :=
    hu'_nhds.filter_mono inf_le_left
  have hu'_mem : ∀ᶠ u' : ℝ in nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8),
      u' ∈ Set.Icc (0 : ℝ) 8 :=
    Filter.mem_inf_of_right (Filter.mem_principal_self (Set.Icc (0 : ℝ) 8))
  filter_upwards [Filter.tendsto_fst.eventually hu_ev,
    Filter.tendsto_snd.eventually hu'_ev,
    Filter.tendsto_snd.eventually hu'_mem] with p hp_u hp_u' hp_mem y
  have h_dil_diff : ∀ z : Fin d → ℝ,
      |matchedDilateOn P i w p.1 f z - matchedDilateOn P i w u₀ f z| ≤ δ := fun z => by
    rw [← Real.dist_eq, dist_comm]
    exact (hp_u z).le
  have hp_adm : Admissible (matchedDilateOn P i w p.1 f) :=
    admissible_matchedDilateOn P i w p.1 hf
  have h_term1 :
      |weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
        weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y| ≤ ε / 3 := by
    have hle := weightedErode_dist_le P v hp_mem hp_adm.continuous hg₀_adm.continuous h_dil_diff y
    have hCδ : C * δ = ε / 3 := by
      dsimp only [δ]
      rw [← div_div, mul_comm C (ε / 3 / C), div_mul_cancel₀ _ hC_pos.ne']
    calc
      |weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
          weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y|
        ≤ C * δ := hle
      _ = ε / 3 := hCδ
  have h_term2 :
      |weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y -
        weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y| < ε / 2 := by
    rw [← Real.dist_eq, dist_comm]
    exact hp_u' y
  have h_tri :
      |weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
        weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y| < ε := by
    have heq :
        weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
          weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y =
        (weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
          weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y) +
        (weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y -
          weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y) := by ring
    calc
      |weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
          weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y|
        = |(weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
            weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y) +
          (weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y -
            weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y)| := by rw [heq]
      _ ≤ |weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y -
            weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y| +
          |weightedErode P v p.2 (matchedDilateOn P i w u₀ f) y -
            weightedErode P v u'₀ (matchedDilateOn P i w u₀ f) y| := abs_add_le _ _
      _ < ε / 3 + ε / 2 := add_lt_add_of_le_of_lt h_term1 h_term2
      _ < ε := by linarith
  rw [dist_comm, Real.dist_eq]
  exact h_tri

lemma erosionMass_matchedDilateOn_joint_continuousOn {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    ContinuousOn (fun p : ℝ × ℝ => erosionMass P v (matchedDilateOn P i w p.1 f) p.2)
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 8) := by
  intro p₀ hp₀
  rcases p₀ with ⟨u₀, u'₀⟩
  have hu'₀ : u'₀ ∈ Set.Icc (0 : ℝ) 8 := hp₀.2
  have h_neBot_nhds : (nhds u₀).NeBot := by
    by_contra hnot
    have hmem : (∅ : Set ℝ) ∈ nhds u₀ :=
      Filter.empty_mem_iff_bot.mpr (Filter.not_neBot.mp hnot)
    rcases Metric.mem_nhds_iff.mp hmem with ⟨r, hr, hball⟩
    exact hball (Metric.mem_ball_self hr)
  have h_neBot_within : (nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8)).NeBot := by
    by_contra hnot
    have hbot : nhds u'₀ ⊓ Filter.principal (Set.Icc (0 : ℝ) 8) = ⊥ :=
      Filter.not_neBot.mp hnot
    have hcompl : (Set.Icc (0 : ℝ) 8)ᶜ ∈ nhds u'₀ := Filter.inf_principal_eq_bot.mp hbot
    rcases Metric.mem_nhds_iff.mp hcompl with ⟨r, hr, hball⟩
    exact hball (Metric.mem_ball_self hr) hu'₀
  have : (nhds u₀ ×ˢ nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8)).NeBot :=
    h_neBot_nhds.prod h_neBot_within
  let K_dil : Set (Fin d → ℝ) :=
    tsupport f + (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)
  have hK_dil : IsCompact K_dil := isCompact_matchedDilate_support P i w hf.hasCompactSupport.isCompact
  have hf_supp : ∀ z ∉ tsupport f, f z = 0 := fun z hz =>
    Function.notMem_support.mp fun hs => hz (subset_tsupport f hs)
  have h_cont : ∀ p : ℝ × ℝ,
      Continuous (fun y => weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y) := fun p =>
    (admissible_weightedErode P v p.2 (admissible_matchedDilateOn P i w p.1 hf)).continuous
  have h_supp : ∀ p : ℝ × ℝ, ∀ y ∉ K_dil,
      weightedErode P v p.2 (matchedDilateOn P i w p.1 f) y = 0 := fun p =>
    weightedErode_eq_zero_of_compl P v p.2
      (admissible_nonneg (admissible_matchedDilateOn P i w p.1 hf))
      (matchedDilateOn_eq_zero_of_compl P i w p.1 (admissible_nonneg hf) hf_supp)
  have h_tendsto :
      Filter.Tendsto
        (fun p : ℝ × ℝ => erosionMass P v (matchedDilateOn P i w p.1 f) p.2)
        (nhds u₀ ×ˢ nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8))
        (nhds (erosionMass P v (matchedDilateOn P i w u₀ f) u'₀)) :=
    mass_tendsto_of_tendstoUniformly hK_dil h_cont (h_cont (u₀, u'₀))
      h_supp (h_supp (u₀, u'₀))
      (weightedErode_matchedDilateOn_joint_tendstoUniformly P i w v hf u₀ hu'₀)
  have hle :
      nhdsWithin (u₀, u'₀) (Set.univ ×ˢ Set.Icc (0 : ℝ) 8) ≤
        nhds u₀ ×ˢ nhdsWithin u'₀ (Set.Icc (0 : ℝ) 8) :=
    Filter.le_prod.mpr
      ⟨(continuousWithinAt_fst (s := Set.univ ×ˢ Set.Icc (0 : ℝ) 8) (p := (u₀, u'₀))).tendsto,
        (continuousWithinAt_snd (s := Set.univ ×ˢ Set.Icc (0 : ℝ) 8) (p := (u₀, u'₀))).tendsto_nhdsWithin
          (fun _ h => h.2)⟩
  exact h_tendsto.mono_left hle

lemma erosionMass_matchedDilateOn_continuous {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f)
    {u' : ℝ} (hu' : u' ∈ Set.Icc (0 : ℝ) 8) :
    Continuous (fun u : ℝ => erosionMass P v (matchedDilateOn P i w u f) u') :=
  continuousOn_univ.mp
    ((erosionMass_matchedDilateOn_joint_continuousOn P i w v hf).comp
      (continuousOn_id.prodMk continuousOn_const) (fun u _ => ⟨Set.mem_univ u, hu'⟩))

private lemma intervalIntegrable_piecewise_grid (G : ℝ → ℝ) (F : Fin N_grid → ℝ → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hGF : ∀ i : Fin N_grid, ∀ u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ), G u = F i u) :
    IntervalIntegrable G volume 0 8 := by
  let a : ℕ → ℝ := fun k => uGrid ⟨min k N_grid, Nat.lt_succ_of_le (min_le_right k N_grid)⟩
  have ha0 : a 0 = 0 := by
    dsimp only [a]
    simp only [Nat.zero_min]
    exact uGrid_zero
  have haN : a N_grid = 8 := by
    dsimp only [a]
    simp only [min_self]
    exact uGrid_last
  have hint : ∀ k < N_grid, IntervalIntegrable G volume (a k) (a (k + 1)) := by
    intro k hk
    let i : Fin N_grid := ⟨k, hk⟩
    have hk0 : a k = uGrid i.castSucc := by
      dsimp only [a, i]
      congr 1
      rw [Fin.ext_iff, Fin.val_castSucc]
      exact min_eq_left hk.le
    have hk1 : a (k + 1) = uGrid i.succ := by
      dsimp only [a, i]
      congr 1
      rw [Fin.ext_iff, Fin.val_succ]
      exact min_eq_left (Nat.succ_le_of_lt hk)
    rw [hk0, hk1]
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hint_on : IntervalIntegrable (F i) volume (uGrid i.castSucc) (uGrid i.succ) :=
      (hF_cont i).intervalIntegrable _ _
    refine hint_on.congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    exact (hGF i u ⟨hu.1.le, hu.2⟩).symm
  have htot := IntervalIntegrable.trans_iterate hint
  rwa [ha0, haN] at htot

lemma intervalIntegrable_erosionMass_matchedDilate {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) {u' : ℝ} (hu' : u' ∈ Set.Icc (0 : ℝ) 8) :
    IntervalIntegrable (fun u : ℝ => erosionMass P v (matchedDilate P w u f) u')
      MeasureTheory.volume 0 8 := by
  refine intervalIntegrable_piecewise_grid _
    (fun i u => erosionMass P v (matchedDilateOn P i w u f) u')
    (fun i => erosionMass_matchedDilateOn_continuous P i w v hf hu') ?_
  intro i u hu
  rw [matchedDilate_eq_on_Ico P i w hu f]

theorem integrated_intertwining {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) {u' : ℝ} (hu' : u' ∈ Set.Icc (0 : ℝ) 8) :
    erosionMass P v f u' ≤
      (∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) u') +
        erosionMass P v (weightedErode P w 8 f) u' := by
  let g : (Fin d → ℝ) → ℝ := weightedErode P v u' f
  have hg : Admissible g := admissible_weightedErode P v u' hf
  have hexact :
      (∫ u in (0 : ℝ)..8, mass (matchedDilate P w u g)) + erosionMass P w g 8 = mass g :=
    exact_mass_preservation P w hg
  have hint_lhs :
      IntervalIntegrable (fun u : ℝ => mass (matchedDilate P w u g)) volume 0 8 := by
    refine intervalIntegrable_piecewise_grid _
      (fun i u => mass (matchedDilateOn P i w u g))
      (fun i => mass_matchedDilateOn_continuous P i w hg) ?_
    intro i u hu
    rw [matchedDilate_eq_on_Ico P i w hu g]
  have hint_rhs :
      IntervalIntegrable (fun u : ℝ => erosionMass P v (matchedDilate P w u f) u') volume 0 8 :=
    intervalIntegrable_erosionMass_matchedDilate P w v hf hu'
  have hint_mono :
      (∫ u in (0 : ℝ)..8, mass (matchedDilate P w u g)) ≤
        ∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) u' :=
    intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 8) hint_lhs hint_rhs
      (fun u _ => mass_matchedDilate_intertwine P w v u u' hf)
  have hend : erosionMass P w g 8 ≤ erosionMass P v (weightedErode P w 8 f) u' :=
    mass_endpoint_intertwine P w v u' hf
  have hmass_eq : erosionMass P v f u' = mass g := rfl
  linarith

end KomlosConjecture.Propagation.Intertwining

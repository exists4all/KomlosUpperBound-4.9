import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Grid.ProfileTable
import Main.Profile.WeightedErosion
import Main.Profile.MatchedDilation
import Main.Propagation.Intertwining
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Propagation.Potentials

open MeasureTheory
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Profile.WeightedErosion
open KomlosConjecture.Profile.MatchedDilation
open KomlosConjecture.Propagation.Intertwining

noncomputable def speedFun (P : ProfileData) (u : ℝ) : ℝ :=
  P.speedVal (timeIntervalIdx u)

noncomputable def dilationFun (P : ProfileData) (u : ℝ) : ℝ :=
  P.LVal (timeIntervalIdx u)

noncomputable def potentialF {d : ℕ} (P : ProfileData) (v : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..8, speedFun P u * erosionMass P v f u

noncomputable def potentialG {d : ℕ} (P : ProfileData) (v : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) : ℝ :=
  P.LVal ⟨0, by decide⟩ * mass f -
    ∑ i : Fin N_grid, P.dVal i * erosionMass P v f (uGrid i.succ)

private lemma continuousOn_sum_univ {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {S : Set X} {g : ι → X → ℝ} (hg : ∀ j, ContinuousOn (g j) S) :
    ContinuousOn (fun x => ∑ j : ι, g j x) S := by
  have h : ∀ s : Finset ι, ContinuousOn (fun x => ∑ j ∈ s, g j x) S := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) S)
    | @insert a s ha ih =>
        have heq : (fun x => ∑ j ∈ insert a s, g j x) = fun x => g a x + ∑ j ∈ s, g j x := by
          ext x
          exact Finset.sum_insert ha
        rw [heq]
        exact (hg a).add ih
  exact h Finset.univ

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {g : ι → X → ℝ} (hg : ∀ j, Continuous (g j)) :
    Continuous (fun x => ∑ j : ι, g j x) := by
  have h : ∀ s : Finset ι, Continuous (fun x => ∑ j ∈ s, g j x) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    | @insert a s ha ih =>
        have heq : (fun x => ∑ j ∈ insert a s, g j x) = fun x => g a x + ∑ j ∈ s, g j x := by
          ext x
          exact Finset.sum_insert ha
        rw [heq]
        exact (hg a).add ih
  exact h Finset.univ

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (S : Finset ι)
    {T : ι → ℝ → ℝ} {a b : ℝ}
    (hT : ∀ i ∈ S, IntervalIntegrable (T i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ S, T i u) MeasureTheory.volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (intervalIntegrable_const :
          IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume a b)
  | @insert k S hk ih =>
      have heq : (fun u => ∑ i ∈ insert k S, T i u) = fun u => T k u + ∑ i ∈ S, T i u := by
        ext u
        exact Finset.sum_insert hk
      rw [heq]
      exact (hT k (Finset.mem_insert_self k S)).add
        (ih fun i hi => hT i (Finset.mem_insert_of_mem hi))

private lemma sum_fin_succ_sub_castSucc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  have h1 := Fin.sum_univ_succ g
  have h2 := Fin.sum_univ_castSucc g
  rw [Finset.sum_sub_distrib]
  linarith

private lemma integral_zero_eight_eq_sum (φ : ℝ → ℝ)
    (hφ : ∀ i : Fin N_grid,
      IntervalIntegrable φ MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ)) :
    ∫ u in (0 : ℝ)..8, φ u =
      ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ), φ u := by
  let a : ℕ → ℝ := fun k => uGrid ⟨min k N_grid, Nat.lt_succ_of_le (min_le_right k N_grid)⟩
  have ha0 : a 0 = 0 := by
    dsimp only [a]
    simp only [Nat.zero_min]
    exact uGrid_zero
  have haN : a N_grid = 8 := by
    dsimp only [a]
    simp only [min_self]
    exact uGrid_last
  have ha_step : ∀ k (hk : k < N_grid),
      a k = uGrid (⟨k, hk⟩ : Fin N_grid).castSucc ∧
        a (k + 1) = uGrid (⟨k, hk⟩ : Fin N_grid).succ := by
    intro k hk
    dsimp only [a]
    constructor
    · congr 1
      rw [Fin.ext_iff, Fin.val_castSucc]
      exact min_eq_left hk.le
    · congr 1
      rw [Fin.ext_iff, Fin.val_succ]
      exact min_eq_left (Nat.succ_le_of_lt hk)
  have hint : ∀ k < N_grid,
      IntervalIntegrable φ MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    rcases ha_step k hk with ⟨hk0, hk1⟩
    rw [hk0, hk1]
    exact hφ ⟨k, hk⟩
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum_adj
  rw [← hsum_adj]
  have hsum_fin :
      ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ), φ u =
        ∑ i : Fin N_grid, ∫ u in (a (i : ℕ))..(a ((i : ℕ) + 1)), φ u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases ha_step (i : ℕ) i.isLt with ⟨hi0, hi1⟩
    have hi_eq : (⟨(i : ℕ), i.isLt⟩ : Fin N_grid) = i := Fin.ext rfl
    rw [hi_eq] at hi0 hi1
    rw [hi0, hi1]
  rw [hsum_fin, Fin.sum_univ_eq_sum_range (fun k => ∫ u in (a k)..(a (k + 1)), φ u) N_grid]

private lemma intervalIntegrable_piecewise_grid (G : ℝ → ℝ) (F : Fin N_grid → ℝ → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hGF : ∀ i : Fin N_grid, ∀ u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ), G u = F i u) :
    IntervalIntegrable G MeasureTheory.volume 0 8 := by
  let a : ℕ → ℝ := fun k => uGrid ⟨min k N_grid, Nat.lt_succ_of_le (min_le_right k N_grid)⟩
  have ha0 : a 0 = 0 := by
    dsimp only [a]
    simp only [Nat.zero_min]
    exact uGrid_zero
  have haN : a N_grid = 8 := by
    dsimp only [a]
    simp only [min_self]
    exact uGrid_last
  have hint : ∀ k < N_grid, IntervalIntegrable G MeasureTheory.volume (a k) (a (k + 1)) := by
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
    have hint_on :
        IntervalIntegrable (F i) MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) :=
      (hF_cont i).intervalIntegrable _ _
    refine hint_on.congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    exact (hGF i u ⟨hu.1.le, hu.2⟩).symm
  have htot := IntervalIntegrable.trans_iterate hint
  rwa [ha0, haN] at htot

private lemma integral_zero_eight_piecewise_grid (G : ℝ → ℝ) (F : Fin N_grid → ℝ → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hGF : ∀ i : Fin N_grid, ∀ u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ), G u = F i u) :
    ∫ u in (0 : ℝ)..8, G u =
      ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ), F i u := by
  have hint_each : ∀ i : Fin N_grid,
      IntervalIntegrable G MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) := by
    intro i
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    refine ((hF_cont i).intervalIntegrable _ _).congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    exact (hGF i u ⟨hu.1.le, hu.2⟩).symm
  rw [integral_zero_eight_eq_sum G hint_each]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  refine intervalIntegral.integral_congr_uIoo ?_
  intro u hu
  rw [Set.uIoo_of_le hle] at hu
  exact hGF i u ⟨hu.1.le, hu.2⟩

private lemma continuousOn_intervalIntegral_of_continuousOn
    {Φ : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.Icc c d ×ˢ Set.Icc a b)) :
    ContinuousOn (fun x => ∫ y in a..b, Φ x y) (Set.Icc c d) := by
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK : IsCompact (Set.Icc c d ×ˢ Set.Icc a b) := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn (Function.uncurry Φ) (Set.Icc c d ×ˢ Set.Icc a b) :=
    hK.uniformContinuousOn_of_continuous hΦ
  have hlen_pos : 0 < b - a + 1 := by linarith
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε hlen_pos
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  refine ⟨δ, hδ, fun {x} hx hdist => ?_⟩
  have hx_int : IntervalIntegrable (Φ x) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hΦ.comp' (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx, hy⟩
  have hx₀_int : IntervalIntegrable (Φ x₀) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
    exact hΦ.comp' (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx₀, hy⟩
  have hbound : ∀ y ∈ Set.uIoc a b, ‖Φ x y - Φ x₀ y‖ ≤ η := by
    intro y hy
    rw [Set.uIoc_of_le hab] at hy
    have hy_Icc : y ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hy
    have hp_dist : dist (x, y) (x₀, y) < δ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hdist hδ
    have hΦ_dist := hδ_spec (x, y) ⟨hx, hy_Icc⟩ (x₀, y) ⟨hx₀, hy_Icc⟩ hp_dist
    rw [Real.dist_eq] at hΦ_dist
    rw [Real.norm_eq_abs]
    exact hΦ_dist.le
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hsub : (∫ y in a..b, Φ x y) - ∫ y in a..b, Φ x₀ y =
      ∫ y in a..b, (Φ x y - Φ x₀ y) :=
    (intervalIntegral.integral_sub hx_int hx₀_int).symm
  rw [dist_eq_norm, hsub]
  have hab_abs : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
  have hlt : η * |b - a| < ε := by
    rw [hab_abs]
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlen_pos, mul_add, mul_one]
    linarith
  exact lt_of_le_of_lt hnorm hlt

private lemma continuous_intervalIntegral_of_continuousOn
    {Φ : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hΦ : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc a b)) :
    Continuous (fun u => ∫ u' in a..b, Φ u u') := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hcontOn : ContinuousOn (fun u => ∫ u' in a..b, Φ u u') (Set.Icc (u₀ - 1) (u₀ + 1)) :=
    continuousOn_intervalIntegral_of_continuousOn hab
      (hΦ.mono (Set.prod_mono (Set.subset_univ _) le_rfl))
  exact hcontOn.continuousAt
    (Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Set.Ioo_subset_Icc_self)

lemma speedFun_nonneg (P : ProfileData) (u : ℝ) : 0 ≤ speedFun P u :=
  speedVal_nonneg P (timeIntervalIdx u)

lemma potentialF_smul {d : ℕ} (P : ProfileData) (v : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : (Fin d → ℝ) → ℝ) :
    potentialF P v (fun y => c * f y) = c * potentialF P v f := by
  unfold potentialF
  have hem : ∀ u : ℝ, erosionMass P v (fun y => c * f y) u = c * erosionMass P v f u := by
    intro u
    unfold erosionMass
    have heq : weightedErode P v u (fun y => c * f y) =
        fun y => c * weightedErode P v u f y :=
      funext (weightedErode_smul P v u hc f)
    rw [heq, mass_smul]
  have hcongr :
      (fun u : ℝ => speedFun P u * erosionMass P v (fun y => c * f y) u) =
        fun u => c * (speedFun P u * erosionMass P v f u) := by
    ext u
    rw [hem u]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul]

lemma potentialG_smul {d : ℕ} (P : ProfileData) (v : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (f : (Fin d → ℝ) → ℝ) :
    potentialG P v (fun y => c * f y) = c * potentialG P v f := by
  unfold potentialG
  have hem : ∀ u : ℝ, erosionMass P v (fun y => c * f y) u = c * erosionMass P v f u := by
    intro u
    unfold erosionMass
    have heq : weightedErode P v u (fun y => c * f y) =
        fun y => c * weightedErode P v u f y :=
      funext (weightedErode_smul P v u hc f)
    rw [heq, mass_smul]
  rw [mass_smul]
  have hsum :
      ∑ i : Fin N_grid, P.dVal i * erosionMass P v (fun y => c * f y) (uGrid i.succ) =
        c * ∑ i : Fin N_grid, P.dVal i * erosionMass P v f (uGrid i.succ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hem]
    ring
  rw [hsum]
  ring

lemma potentialF_zero {d : ℕ} (P : ProfileData) (v : Fin d → ℝ) :
    potentialF P v (fun _ => 0) = 0 := by
  have h := potentialF_smul P v (le_refl (0 : ℝ)) (fun _ => 0)
  simpa only [zero_mul] using h

lemma potentialG_zero {d : ℕ} (P : ProfileData) (v : Fin d → ℝ) :
    potentialG P v (fun _ => 0) = 0 := by
  have h := potentialG_smul P v (le_refl (0 : ℝ)) (fun _ => 0)
  simpa only [zero_mul] using h

lemma potentialF_eq_sum {d : ℕ} (P : ProfileData) (v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    potentialF P v f =
      ∑ i : Fin N_grid,
        P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ), erosionMass P v f u := by
  unfold potentialF
  rw [integral_zero_eight_piecewise_grid
    (fun u => speedFun P u * erosionMass P v f u)
    (fun i u => P.speedVal i * erosionMass P v f u)
    (fun i => continuous_const.mul (erosionMass_continuous P v hf))
    (fun i u hu => by simp only [speedFun, timeIntervalIdx_eq_of_mem_Ico hu])]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]

lemma potentialF_self_eq {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    potentialF P w f =
      (∫ u in (0 : ℝ)..8, P.TFun u * mass (matchedDilate P w u f)) +
        P.TFun 8 * erosionMass P w f 8 := by
  have hint_prod : ∀ i : Fin N_grid,
      (P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ), erosionMass P w f u) -
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            P.TFun u * mass (matchedDilateOn P i w u f) =
        P.TFun (uGrid i.succ) * erosionMass P w f (uGrid i.succ) -
          P.TFun (uGrid i.castSucc) * erosionMass P w f (uGrid i.castSucc) := by
    intro i
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hcont : ContinuousOn (fun u => P.TFun u * erosionMass P w f u)
        (Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :=
      ((TFun_continuous P).mul (erosionMass_continuous P w hf)).continuousOn
    have hderiv : ∀ u ∈ Set.Ioo (uGrid i.castSucc) (uGrid i.succ),
        HasDerivAt (fun t => P.TFun t * erosionMass P w f t)
          (P.speedVal i * erosionMass P w f u + P.TFun u * erosionDerivRhs P w i f u) u :=
      fun u hu => (TFun_hasDerivAt P i hu).mul (erosionMass_hasDerivAt_interval P w i hf hu)
    have hint1 : IntervalIntegrable (fun u => P.speedVal i * erosionMass P w f u)
        MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) :=
      (continuous_const.mul (erosionMass_continuous P w hf)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u => P.TFun u * erosionDerivRhs P w i f u)
        MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) :=
      ((TFun_continuous P).mul (erosionDerivRhs_continuous P w i hf)).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hderiv
      (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
    have hneg :
        (fun u => P.TFun u * erosionDerivRhs P w i f u) =
          fun u => -(P.TFun u * mass (matchedDilateOn P i w u f)) := by
      ext u
      rw [mass_matchedDilateOn_eq_neg_deriv P i w u hf]
      ring
    rw [hneg, intervalIntegral.integral_neg] at hftc
    linarith
  have hdil_eq :
      ∫ u in (0 : ℝ)..8, P.TFun u * mass (matchedDilate P w u f) =
        ∑ i : Fin N_grid,
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            P.TFun u * mass (matchedDilateOn P i w u f) :=
    integral_zero_eight_piecewise_grid
      (fun u => P.TFun u * mass (matchedDilate P w u f))
      (fun i u => P.TFun u * mass (matchedDilateOn P i w u f))
      (fun i => (TFun_continuous P).mul (mass_matchedDilateOn_continuous P i w hf))
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu f])
  have hsum :
      potentialF P w f - ∫ u in (0 : ℝ)..8, P.TFun u * mass (matchedDilate P w u f) =
        ∑ i : Fin N_grid,
          (P.TFun (uGrid i.succ) * erosionMass P w f (uGrid i.succ) -
            P.TFun (uGrid i.castSucc) * erosionMass P w f (uGrid i.castSucc)) := by
    rw [potentialF_eq_sum P w hf, hdil_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hint_prod i
  have htel :=
    sum_fin_succ_sub_castSucc (fun k => P.TFun (uGrid k) * erosionMass P w f (uGrid k))
  have hlast_idx : Fin.last N_grid = ⟨N_grid, by decide⟩ := by
    rw [Fin.ext_iff, Fin.val_last]
  rw [hlast_idx, uGrid_last, uGrid_zero, TFun_zero, zero_mul, sub_zero] at htel
  linarith

lemma potentialG_self_eq {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    potentialG P w f =
      ∫ u in (0 : ℝ)..8, dilationFun P u * mass (matchedDilate P w u f) := by
  have hint_eq :
      ∫ u in (0 : ℝ)..8, dilationFun P u * mass (matchedDilate P w u f) =
        ∑ i : Fin N_grid,
          P.LVal i *
            (erosionMass P w f (uGrid i.castSucc) - erosionMass P w f (uGrid i.succ)) := by
    rw [integral_zero_eight_piecewise_grid
      (fun u => dilationFun P u * mass (matchedDilate P w u f))
      (fun i u => P.LVal i * mass (matchedDilateOn P i w u f))
      (fun i => continuous_const.mul (mass_matchedDilateOn_continuous P i w hf))
      (fun i u hu => by
        dsimp only [dilationFun]
        rw [timeIntervalIdx_eq_of_mem_Ico hu, matchedDilate_eq_on_Ico P i w hu f])]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hcongr :
        ∫ u in (uGrid i.castSucc)..(uGrid i.succ), mass (matchedDilateOn P i w u f) =
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ), mass (matchedDilate P w u f) := by
      refine intervalIntegral.integral_congr_uIoo ?_
      intro u hu
      rw [Set.uIoo_of_le hle] at hu
      dsimp only
      rw [matchedDilate_eq_on_Ico P i w ⟨hu.1.le, hu.2⟩ f]
    rw [intervalIntegral.integral_const_mul, hcongr, integral_matchedDilate_interval P i w hf]
  let L_ext : Fin (N_grid + 1) → ℝ := Fin.snoc P.LVal 0
  have htel := sum_fin_succ_sub_castSucc (fun k => L_ext k * erosionMass P w f (uGrid k))
  have h0_idx : (0 : Fin (N_grid + 1)) = (⟨0, by decide⟩ : Fin N_grid).castSucc := by
    rw [Fin.ext_iff, Fin.val_zero, Fin.val_castSucc]
  have hL0 : L_ext 0 = P.LVal ⟨0, by decide⟩ := by
    dsimp only [L_ext]
    rw [h0_idx, Fin.snoc_castSucc]
  have hLlast : L_ext (Fin.last N_grid) = 0 := by
    dsimp only [L_ext]
    rw [Fin.snoc_last]
  have hm0 : erosionMass P w f (uGrid 0) = mass f := by
    rw [uGrid_zero]
    unfold erosionMass
    rw [weightedErode_zero_time P w hf]
  rw [hL0, hLlast, zero_mul, hm0, zero_sub] at htel
  have hsplit :
      ∑ i : Fin N_grid,
          P.LVal i *
            (erosionMass P w f (uGrid i.castSucc) - erosionMass P w f (uGrid i.succ)) =
        -(∑ i : Fin N_grid,
            (L_ext i.succ * erosionMass P w f (uGrid i.succ) -
              L_ext i.castSucc * erosionMass P w f (uGrid i.castSucc))) -
          ∑ i : Fin N_grid, P.dVal i * erosionMass P w f (uGrid i.succ) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLi : L_ext i.castSucc = P.LVal i := by
      dsimp only [L_ext]
      rw [Fin.snoc_castSucc]
    have hdi : P.dVal i = L_ext i.castSucc - L_ext i.succ := rfl
    rw [hdi, hLi]
    ring
  rw [hint_eq, hsplit, htel]
  unfold potentialG
  ring

lemma potentialF_matchedDilateOn_continuous {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Continuous (fun u => potentialF P v (matchedDilateOn P i w u f)) := by
  have heq :
      (fun u => potentialF P v (matchedDilateOn P i w u f)) =
        fun u => ∑ k : Fin N_grid, P.speedVal k *
          ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
            erosionMass P v (matchedDilateOn P i w u f) u' := by
    ext u
    exact potentialF_eq_sum P v (admissible_matchedDilateOn P i w u hf)
  rw [heq]
  refine continuous_sum_univ fun k => ?_
  refine continuous_const.mul ?_
  have hle : uGrid k.castSucc ≤ uGrid k.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
  have hcont_joint : ContinuousOn
      (Function.uncurry (fun u u' => erosionMass P v (matchedDilateOn P i w u f) u'))
      (Set.univ ×ˢ Set.Icc (uGrid k.castSucc) (uGrid k.succ)) :=
    (erosionMass_matchedDilateOn_joint_continuousOn P i w v hf).mono
      (Set.prod_mono le_rfl (Set.Icc_subset_Icc (uGrid_nonneg _) (uGrid_le_eight _)))
  exact continuous_intervalIntegral_of_continuousOn hle hcont_joint

lemma potentialG_matchedDilateOn_continuous {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Continuous (fun u => potentialG P v (matchedDilateOn P i w u f)) := by
  unfold potentialG
  refine (continuous_const.mul (mass_matchedDilateOn_continuous P i w hf)).sub ?_
  refine continuous_sum_univ fun k => ?_
  refine continuous_const.mul ?_
  exact erosionMass_matchedDilateOn_continuous P i w v hf ⟨uGrid_nonneg _, uGrid_le_eight _⟩

lemma intervalIntegrable_potentialF_matchedDilate {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    IntervalIntegrable (fun u => potentialF P v (matchedDilate P w u f))
      MeasureTheory.volume 0 8 := by
  refine intervalIntegrable_piecewise_grid _
    (fun i u => potentialF P v (matchedDilateOn P i w u f))
    (fun i => potentialF_matchedDilateOn_continuous P i w v hf) ?_
  intro i u hu
  rw [matchedDilate_eq_on_Ico P i w hu f]

lemma intervalIntegrable_potentialG_matchedDilate {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    IntervalIntegrable (fun u => potentialG P v (matchedDilate P w u f))
      MeasureTheory.volume 0 8 := by
  refine intervalIntegrable_piecewise_grid _
    (fun i u => potentialG P v (matchedDilateOn P i w u f))
    (fun i => potentialG_matchedDilateOn_continuous P i w v hf) ?_
  intro i u hu
  rw [matchedDilate_eq_on_Ico P i w hu f]

theorem potentialF_propagation {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    potentialF P v f ≤
      (∫ u in (0 : ℝ)..8, potentialF P v (matchedDilate P w u f)) +
        potentialF P v (weightedErode P w 8 f) := by
  have houter :
      ∫ u in (0 : ℝ)..8, potentialF P v (matchedDilate P w u f) =
        ∑ i : Fin N_grid,
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            potentialF P v (matchedDilateOn P i w u f) :=
    integral_zero_eight_piecewise_grid
      (fun u => potentialF P v (matchedDilate P w u f))
      (fun i u => potentialF P v (matchedDilateOn P i w u f))
      (fun i => potentialF_matchedDilateOn_continuous P i w v hf)
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu f])
  have hinner_split : ∀ i : Fin N_grid,
      ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          potentialF P v (matchedDilateOn P i w u f) =
        ∑ k : Fin N_grid, P.speedVal k *
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
              erosionMass P v (matchedDilateOn P i w u f) u' := by
    intro i
    have hexp :
        (fun u => potentialF P v (matchedDilateOn P i w u f)) =
          fun u => ∑ k : Fin N_grid, P.speedVal k *
            ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
              erosionMass P v (matchedDilateOn P i w u f) u' := by
      ext u
      exact potentialF_eq_sum P v (admissible_matchedDilateOn P i w u hf)
    have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin N_grid)),
        IntervalIntegrable
          (fun u => P.speedVal k *
            ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
              erosionMass P v (matchedDilateOn P i w u f) u')
          MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) := by
      intro k _
      have hk_le : uGrid k.castSucc ≤ uGrid k.succ :=
        uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
      have hcont_joint : ContinuousOn
          (Function.uncurry (fun u u' => erosionMass P v (matchedDilateOn P i w u f) u'))
          (Set.univ ×ˢ Set.Icc (uGrid k.castSucc) (uGrid k.succ)) :=
        (erosionMass_matchedDilateOn_joint_continuousOn P i w v hf).mono
          (Set.prod_mono le_rfl (Set.Icc_subset_Icc (uGrid_nonneg _) (uGrid_le_eight _)))
      exact (continuous_const.mul
        (continuous_intervalIntegral_of_continuousOn hk_le hcont_joint)).intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_finsetSum hint_k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hfubini : ∀ i k : Fin N_grid,
      ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
            erosionMass P v (matchedDilateOn P i w u f) u' =
        ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
          ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            erosionMass P v (matchedDilateOn P i w u f) u' := by
    intro i k
    have hi_le : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hk_le : uGrid k.castSucc ≤ uGrid k.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
    have hcont : ContinuousOn
        (Function.uncurry (fun u u' => erosionMass P v (matchedDilateOn P i w u f) u'))
        (Set.Icc (uGrid i.castSucc) (uGrid i.succ) ×ˢ
          Set.Icc (uGrid k.castSucc) (uGrid k.succ)) :=
      (erosionMass_matchedDilateOn_joint_continuousOn P i w v hf).mono
        (Set.prod_mono (Set.subset_univ _)
          (Set.Icc_subset_Icc (uGrid_nonneg _) (uGrid_le_eight _)))
    have hint_Icc : IntegrableOn
        (Function.uncurry (fun u u' => erosionMass P v (matchedDilateOn P i w u f) u'))
        (Set.Icc (uGrid i.castSucc) (uGrid i.succ) ×ˢ
          Set.Icc (uGrid k.castSucc) (uGrid k.succ))
        MeasureTheory.volume :=
      hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hsub :
        Set.uIoc (uGrid i.castSucc) (uGrid i.succ) ×ˢ
            Set.uIoc (uGrid k.castSucc) (uGrid k.succ) ⊆
          Set.Icc (uGrid i.castSucc) (uGrid i.succ) ×ˢ
            Set.Icc (uGrid k.castSucc) (uGrid k.succ) := by
      refine Set.prod_mono ?_ ?_
      · rw [Set.uIoc_of_le hi_le]
        exact Set.Ioc_subset_Icc_self
      · rw [Set.uIoc_of_le hk_le]
        exact Set.Ioc_subset_Icc_self
    exact MeasureTheory.intervalIntegral_intervalIntegral_swap (hint_Icc.mono_set hsub)
  have hinner_u'_cont : ∀ i : Fin N_grid,
      ContinuousOn
        (fun u' => ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          erosionMass P v (matchedDilateOn P i w u f) u')
        (Set.Icc (0 : ℝ) 8) := by
    intro i
    have hi_le : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hcont_swap : ContinuousOn
        (Function.uncurry (fun u' u => erosionMass P v (matchedDilateOn P i w u f) u'))
        (Set.Icc (0 : ℝ) 8 ×ˢ Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :=
      (erosionMass_matchedDilateOn_joint_continuousOn P i w v hf).comp
        continuous_swap.continuousOn (fun p hp => ⟨Set.mem_univ p.2, hp.1⟩)
    exact continuousOn_intervalIntegral_of_continuousOn hi_le hcont_swap
  have h_eq_matched :
      ∫ u in (0 : ℝ)..8, potentialF P v (matchedDilate P w u f) =
        ∑ k : Fin N_grid, P.speedVal k *
          ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
            ∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) u' := by
    rw [houter]
    have h1 :
        ∑ i : Fin N_grid,
            ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
              potentialF P v (matchedDilateOn P i w u f) =
          ∑ i : Fin N_grid, ∑ k : Fin N_grid, P.speedVal k *
            ∫ u' in (uGrid k.castSucc)..(uGrid k.succ),
              ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
                erosionMass P v (matchedDilateOn P i w u f) u' := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hinner_split i]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hfubini i k]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hk_le : uGrid k.castSucc ≤ uGrid k.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
    have h_int_each : ∀ i ∈ (Finset.univ : Finset (Fin N_grid)),
        IntervalIntegrable
          (fun u' => ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            erosionMass P v (matchedDilateOn P i w u f) u')
          MeasureTheory.volume (uGrid k.castSucc) (uGrid k.succ) := by
      intro i _
      exact ContinuousOn.intervalIntegrable_of_Icc hk_le
        ((hinner_u'_cont i).mono (Set.Icc_subset_Icc (uGrid_nonneg _) (uGrid_le_eight _)))
    rw [← intervalIntegral.integral_finsetSum h_int_each]
    refine intervalIntegral.integral_congr_uIoo ?_
    intro u' hu'
    rw [Set.uIoo_of_le hk_le] at hu'
    have hu'_Icc : u' ∈ Set.Icc (0 : ℝ) 8 :=
      ⟨le_trans (uGrid_nonneg _) hu'.1.le, le_trans hu'.2.le (uGrid_le_eight _)⟩
    dsimp only
    exact (integral_zero_eight_piecewise_grid
      (fun u => erosionMass P v (matchedDilate P w u f) u')
      (fun i u => erosionMass P v (matchedDilateOn P i w u f) u')
      (fun i => erosionMass_matchedDilateOn_continuous P i w v hf hu'_Icc)
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu f])).symm
  rw [potentialF_eq_sum P v hf, h_eq_matched,
    potentialF_eq_sum P v (admissible_weightedErode P w 8 hf)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (speedVal_nonneg P k)
  have hk_le : uGrid k.castSucc ≤ uGrid k.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
  have hint_L : IntervalIntegrable (erosionMass P v f)
      MeasureTheory.volume (uGrid k.castSucc) (uGrid k.succ) :=
    (erosionMass_continuous P v hf).intervalIntegrable _ _
  have hint_R1 : IntervalIntegrable
      (fun u' => ∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) u')
      MeasureTheory.volume (uGrid k.castSucc) (uGrid k.succ) := by
    have hcont_sum : ContinuousOn
        (fun u' => ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          erosionMass P v (matchedDilateOn P i w u f) u')
        (Set.Icc (uGrid k.castSucc) (uGrid k.succ)) :=
      (continuousOn_sum_univ hinner_u'_cont).mono
        (Set.Icc_subset_Icc (uGrid_nonneg _) (uGrid_le_eight _))
    refine ContinuousOn.intervalIntegrable_of_Icc hk_le (hcont_sum.congr ?_)
    intro u' hu'
    have hu'_Icc : u' ∈ Set.Icc (0 : ℝ) 8 :=
      ⟨le_trans (uGrid_nonneg _) hu'.1, le_trans hu'.2 (uGrid_le_eight _)⟩
    exact integral_zero_eight_piecewise_grid
      (fun u => erosionMass P v (matchedDilate P w u f) u')
      (fun i u => erosionMass P v (matchedDilateOn P i w u f) u')
      (fun i => erosionMass_matchedDilateOn_continuous P i w v hf hu'_Icc)
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu f])
  have hint_R2 : IntervalIntegrable (erosionMass P v (weightedErode P w 8 f))
      MeasureTheory.volume (uGrid k.castSucc) (uGrid k.succ) :=
    (erosionMass_continuous P v (admissible_weightedErode P w 8 hf)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hint_R1 hint_R2]
  refine intervalIntegral.integral_mono_on hk_le hint_L (hint_R1.add hint_R2) fun u' hu' => ?_
  have hu'_Icc : u' ∈ Set.Icc (0 : ℝ) 8 :=
    ⟨le_trans (uGrid_nonneg _) hu'.1, le_trans hu'.2 (uGrid_le_eight _)⟩
  exact integrated_intertwining P w v hf hu'_Icc

theorem potentialG_propagation {d : ℕ} (P : ProfileData) (w v : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    (∫ u in (0 : ℝ)..8, potentialG P v (matchedDilate P w u f)) +
      potentialG P v (weightedErode P w 8 f) ≤ potentialG P v f := by
  have hint_mass : IntervalIntegrable (fun u => mass (matchedDilate P w u f))
      MeasureTheory.volume 0 8 := by
    refine intervalIntegrable_piecewise_grid _
      (fun i u => mass (matchedDilateOn P i w u f))
      (fun i => mass_matchedDilateOn_continuous P i w hf) ?_
    intro i u hu
    rw [matchedDilate_eq_on_Ico P i w hu f]
  have hint_Lmass :
      IntervalIntegrable (fun u => P.LVal ⟨0, by decide⟩ * mass (matchedDilate P w u f))
        MeasureTheory.volume 0 8 :=
    hint_mass.const_mul (P.LVal ⟨0, by decide⟩)
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin N_grid)),
      IntervalIntegrable
        (fun u => P.dVal i * erosionMass P v (matchedDilate P w u f) (uGrid i.succ))
        MeasureTheory.volume 0 8 := by
    intro i _
    exact (intervalIntegrable_erosionMass_matchedDilate P w v hf
      ⟨uGrid_nonneg _, uGrid_le_eight _⟩).const_mul (P.dVal i)
  have hint_sum : IntervalIntegrable
      (fun u => ∑ i : Fin N_grid,
        P.dVal i * erosionMass P v (matchedDilate P w u f) (uGrid i.succ))
      MeasureTheory.volume 0 8 :=
    intervalIntegrable_finset_sum_fun Finset.univ hint_term
  have hG_int :
      ∫ u in (0 : ℝ)..8, potentialG P v (matchedDilate P w u f) =
        P.LVal ⟨0, by decide⟩ * (∫ u in (0 : ℝ)..8, mass (matchedDilate P w u f)) -
          ∑ i : Fin N_grid, P.dVal i *
            ∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) (uGrid i.succ) := by
    change ∫ u in (0 : ℝ)..8,
        (P.LVal ⟨0, by decide⟩ * mass (matchedDilate P w u f) -
          ∑ i : Fin N_grid, P.dVal i * erosionMass P v (matchedDilate P w u f) (uGrid i.succ)) = _
    rw [intervalIntegral.integral_sub hint_Lmass hint_sum,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hint_term]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul]
  have hexact := exact_mass_preservation P w hf
  have hm8 : mass (weightedErode P w 8 f) = erosionMass P w f 8 := rfl
  have hL0_eq :
      P.LVal ⟨0, by decide⟩ * (∫ u in (0 : ℝ)..8, mass (matchedDilate P w u f)) +
          P.LVal ⟨0, by decide⟩ * erosionMass P w f 8 =
        P.LVal ⟨0, by decide⟩ * mass f := by
    rw [← mul_add, hexact]
  have hsum_le :
      ∑ i : Fin N_grid, P.dVal i * erosionMass P v f (uGrid i.succ) ≤
        ∑ i : Fin N_grid, P.dVal i *
          ((∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) (uGrid i.succ)) +
            erosionMass P v (weightedErode P w 8 f) (uGrid i.succ)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (dVal_nonneg P i)
    exact integrated_intertwining P w v hf ⟨uGrid_nonneg _, uGrid_le_eight _⟩
  have hsum_split :
      (∑ i : Fin N_grid, P.dVal i *
          ∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) (uGrid i.succ)) +
        ∑ i : Fin N_grid, P.dVal i * erosionMass P v (weightedErode P w 8 f) (uGrid i.succ) =
      ∑ i : Fin N_grid, P.dVal i *
        ((∫ u in (0 : ℝ)..8, erosionMass P v (matchedDilate P w u f) (uGrid i.succ)) +
          erosionMass P v (weightedErode P w 8 f) (uGrid i.succ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hG_int]
  unfold potentialG
  rw [hm8]
  linarith

end KomlosConjecture.Propagation.Potentials

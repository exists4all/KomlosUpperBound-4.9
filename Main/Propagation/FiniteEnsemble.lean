import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Grid.ProfileTable
import Main.Recovery.SupportFunctional
import Main.Recovery.Ensemble
import Main.Profile.WeightedErosion
import Main.Profile.MatchedDilation
import Main.Propagation.Potentials
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Propagation.FiniteEnsemble

open MeasureTheory
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Recovery.SupportFunctional
open KomlosConjecture.Recovery.Ensemble
open KomlosConjecture.Profile.WeightedErosion
open KomlosConjecture.Profile.MatchedDilation
open KomlosConjecture.Propagation.Potentials

structure DensityEnsemble (d : ℕ) where
  Idx : Type
  [fintype : Fintype Idx]
  weight : Idx → ℝ
  density : Idx → (Fin d → ℝ) → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  sum_weight : ∑ a : Idx, weight a = 1
  admissible : ∀ a, Admissible (density a)
  even : ∀ a, EvenFun (density a)
  mass_eq_one : ∀ a, mass (density a) = 1

attribute [instance] DensityEnsemble.fintype

noncomputable def DensityEnsemble.toEnsemble {d : ℕ} (D : DensityEnsemble d) : Ensemble d where
  Idx := D.Idx
  fintype := D.fintype
  weight := D.weight
  body := fun a =>
    { carrier := suppBody (D.density a)
      nonempty := suppBody_nonempty (D.admissible a) (by rw [D.mass_eq_one a]; exact zero_lt_one)
      isCompact := suppBody_isCompact (D.admissible a)
      convex := suppBody_convex (D.admissible a)
      symm := suppBody_symm (D.even a) }
  weight_nonneg := D.weight_nonneg
  sum_weight := D.sum_weight

def SatisfiesInvariant {d : ℕ} (P : ProfileData) (δ : ℝ) (D : DensityEnsemble d)
    (z : Fin d → ℝ) : Prop :=
  δ < (∑ a : D.Idx, D.weight a * potentialF P z (D.density a)) ∧
  (∑ a : D.Idx, D.weight a * (potentialG P z (D.density a) - potentialF P z (D.density a))) < δ

private abbrev RawChild (K : ℕ) : Type :=
  Option (Fin N_grid × Fin (K + 1))

private noncomputable def duStep (K : ℕ) (i : Fin N_grid) : ℝ :=
  (uGrid i.succ - uGrid i.castSucc) / (K + 1 : ℝ)

private noncomputable def uSample (K : ℕ) (i : Fin N_grid) (k : Fin (K + 1)) : ℝ :=
  uGrid i.castSucc + (k : ℝ) * duStep K i

private lemma duStep_pos (K : ℕ) (i : Fin N_grid) : 0 < duStep K i :=
  div_pos (uGrid_succ_sub_pos i) (by positivity)

private lemma uSample_mem_Ico (K : ℕ) (i : Fin N_grid) (k : Fin (K + 1)) :
    uSample K i k ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ) := by
  have hdu : 0 < duStep K i := duStep_pos K i
  constructor
  · unfold uSample
    linarith [mul_nonneg (Nat.cast_nonneg (k : ℕ)) hdu.le]
  · have hk : ((k : ℕ) : ℝ) < (K + 1 : ℝ) := by
      have h := Nat.cast_lt (α := ℝ).mpr k.isLt
      push_cast at h
      exact h
    have hmul : (k : ℝ) * duStep K i < (K + 1 : ℝ) * duStep K i :=
      mul_lt_mul_of_pos_right hk hdu
    have hcancel : (K + 1 : ℝ) * duStep K i = uGrid i.succ - uGrid i.castSucc := by
      unfold duStep
      have hne : (K + 1 : ℝ) ≠ 0 := by positivity
      exact mul_div_cancel₀ _ hne
    unfold uSample
    linarith

private lemma uSample_nonneg (K : ℕ) (i : Fin N_grid) (k : Fin (K + 1)) :
    0 ≤ uSample K i k :=
  le_trans (uGrid_nonneg i.castSucc) (uSample_mem_Ico K i k).1

private lemma tendsto_sum_univ {ι : Type*} [Fintype ι] {φ : ι → ℕ → ℝ} {L : ι → ℝ}
    (h : ∀ i : ι, Filter.Tendsto (φ i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun K : ℕ => ∑ i : ι, φ i K) Filter.atTop (nhds (∑ i : ι, L i)) := by
  have hs : ∀ s : Finset ι,
      Filter.Tendsto (fun K : ℕ => ∑ i ∈ s, φ i K) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using tendsto_const_nhds
    | @insert a s ha ih =>
        have h1 : (fun K : ℕ => ∑ i ∈ insert a s, φ i K) =
            fun K : ℕ => φ a K + ∑ i ∈ s, φ i K := by
          ext K
          exact Finset.sum_insert ha
        rw [h1, Finset.sum_insert ha]
        exact (h a).add ih
  exact hs Finset.univ

private lemma integral_zero_eight_piecewise_grid (G : ℝ → ℝ) (F : Fin N_grid → ℝ → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hGF : ∀ i : Fin N_grid, ∀ u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ), G u = F i u) :
    ∫ u in (0 : ℝ)..8, G u =
      ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ), F i u := by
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
  have hint_each : ∀ i : Fin N_grid,
      IntervalIntegrable G MeasureTheory.volume (uGrid i.castSucc) (uGrid i.succ) := by
    intro i
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    refine ((hF_cont i).intervalIntegrable _ _).congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    exact (hGF i u ⟨hu.1.le, hu.2⟩).symm
  have hint : ∀ k < N_grid,
      IntervalIntegrable G MeasureTheory.volume (a k) (a (k + 1)) := by
    intro k hk
    rcases ha_step k hk with ⟨hk0, hk1⟩
    rw [hk0, hk1]
    exact hint_each ⟨k, hk⟩
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum_adj
  rw [← hsum_adj, ← Fin.sum_univ_eq_sum_range (fun k => ∫ u in (a k)..(a (k + 1)), G u) N_grid]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases ha_step (i : ℕ) i.isLt with ⟨hi0, hi1⟩
  have hi_eq : (⟨(i : ℕ), i.isLt⟩ : Fin N_grid) = i := Fin.ext rfl
  rw [hi_eq] at hi0 hi1
  rw [hi0, hi1]
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  refine intervalIntegral.integral_congr_uIoo ?_
  intro u hu
  rw [Set.uIoo_of_le hle] at hu
  exact hGF i u ⟨hu.1.le, hu.2⟩

private lemma sum_subtype_eq_sum_if {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p] [Fintype {x : α // p x}] (g : α → ℝ) :
    ∑ b : {x : α // p x}, g b.1 = ∑ x : α, if p x then g x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
  · intro b _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
  · intro b₁ _ b₂ _ h
    exact Subtype.ext h
  · intro x hx
    exact ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

lemma leftRiemannSum_tendsto_intervalIntegral {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc a b)) :
    Filter.Tendsto
      (fun K : ℕ =>
        ∑ k : Fin (K + 1),
          ((b - a) / (K + 1 : ℝ)) * φ (a + (k : ℝ) * ((b - a) / (K + 1 : ℝ))))
      Filter.atTop (nhds (∫ u in a..b, φ u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlen_pos : 0 < b - a + 1 := by linarith
  let η : ℝ := ε / (b - a + 1)
  have hη : 0 < η := div_pos hε hlen_pos
  have huc : UniformContinuousOn φ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ
  obtain ⟨γ, hγ, hγ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (div_pos hγ hlen_pos)
  refine ⟨K₀, fun K hK => ?_⟩
  let Δ : ℝ := (b - a) / (K + 1 : ℝ)
  have hn_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hΔ_nn : 0 ≤ Δ := div_nonneg (sub_nonneg.mpr hab) hn_pos.le
  have hΔ_lt : Δ < γ := by
    have h1 : 1 / ((K : ℝ) + 1) ≤ 1 / ((K₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hK)
    calc
      Δ = (b - a) * (1 / ((K : ℝ) + 1)) := by
            dsimp only [Δ]
            rw [div_eq_mul_one_div]
      _ ≤ (b - a + 1) * (1 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (b - a + 1) * (1 / ((K₀ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1 hlen_pos.le
      _ < (b - a + 1) * (γ / (b - a + 1)) :=
            mul_lt_mul_of_pos_left hK₀ hlen_pos
      _ = γ := mul_div_cancel₀ γ hlen_pos.ne'
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * Δ
  have ht0 : t 0 = a := by
    dsimp only [t]
    simp only [Nat.cast_zero, zero_mul, add_zero]
  have htN : t (K + 1) = b := by
    dsimp only [t, Δ]
    push_cast
    rw [mul_div_cancel₀ _ hn_pos.ne']
    ring
  have ht_step : ∀ j : ℕ, t (j + 1) - t j = Δ := by
    intro j
    dsimp only [t]
    push_cast
    ring
  have ht_le : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by linarith [ht_step j]
  have ht_mem : ∀ j ≤ K + 1, t j ∈ Set.Icc a b := by
    intro j hj
    dsimp only [t]
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg j) hΔ_nn]
    · have hj_le : (j : ℝ) ≤ (K + 1 : ℝ) := by
        have h := Nat.cast_le (α := ℝ).mpr hj
        push_cast at h
        exact h
      have hmul : (j : ℝ) * Δ ≤ (K + 1 : ℝ) * Δ := mul_le_mul_of_nonneg_right hj_le hΔ_nn
      have htot : (K + 1 : ℝ) * Δ = b - a := mul_div_cancel₀ _ hn_pos.ne'
      linarith
  have hint_sub : ∀ j < K + 1, IntervalIntegrable φ MeasureTheory.volume (t j) (t (j + 1)) := by
    intro j hj
    refine ContinuousOn.intervalIntegrable_of_Icc (ht_le j) ?_
    exact hφ.mono (Set.Icc_subset_Icc (ht_mem j hj.le).1 (ht_mem (j + 1) (Nat.succ_le_of_lt hj)).2)
  have hsum_int :
      ∑ j ∈ Finset.range (K + 1), ∫ u in (t j)..(t (j + 1)), φ u = ∫ u in a..b, φ u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals hint_sub
    rwa [ht0, htN] at h
  have hsum_left :
      ∑ k : Fin (K + 1), Δ * φ (a + (k : ℝ) * Δ) =
        ∑ j ∈ Finset.range (K + 1), Δ * φ (t j) :=
    Fin.sum_univ_eq_sum_range (fun j => Δ * φ (t j)) (K + 1)
  have hterm_bound : ∀ j ∈ Finset.range (K + 1),
      ‖Δ * φ (t j) - ∫ u in (t j)..(t (j + 1)), φ u‖ ≤ η * Δ := by
    intro j hj
    have hj_lt : j < K + 1 := Finset.mem_range.mp hj
    have hconst : Δ * φ (t j) = ∫ u in (t j)..(t (j + 1)), φ (t j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ht_step j]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub j hj_lt)]
    have hbound : ∀ u ∈ Set.uIoc (t j) (t (j + 1)), ‖φ (t j) - φ u‖ ≤ η := by
      intro u hu
      rw [Set.uIoc_of_le (ht_le j)] at hu
      have hu_Icc : u ∈ Set.Icc a b :=
        ⟨le_trans (ht_mem j hj_lt.le).1 hu.1.le,
          le_trans hu.2 (ht_mem (j + 1) (Nat.succ_le_of_lt hj_lt)).2⟩
      have hdist_u : dist (t j) u < γ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu.1)]
        linarith [hu.2, ht_step j]
      have hdist_φ := hγ_spec (t j) (ht_mem j hj_lt.le) u hu_Icc hdist_u
      rw [Real.dist_eq] at hdist_φ
      rw [Real.norm_eq_abs]
      exact hdist_φ.le
    calc
      ‖∫ u in (t j)..(t (j + 1)), (φ (t j) - φ u)‖
        ≤ η * |t (j + 1) - t j| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = η * Δ := by rw [ht_step j, abs_of_nonneg hΔ_nn]
  rw [dist_eq_norm]
  change ‖(∑ k : Fin (K + 1), Δ * φ (a + (k : ℝ) * Δ)) - ∫ u in a..b, φ u‖ < ε
  rw [hsum_left, ← hsum_int, ← Finset.sum_sub_distrib]
  have hle_sum :
      ‖∑ j ∈ Finset.range (K + 1), (Δ * φ (t j) - ∫ u in (t j)..(t (j + 1)), φ u)‖ ≤
        η * (b - a) := by
    calc
      ‖∑ j ∈ Finset.range (K + 1), (Δ * φ (t j) - ∫ u in (t j)..(t (j + 1)), φ u)‖
        ≤ ∑ j ∈ Finset.range (K + 1), ‖Δ * φ (t j) - ∫ u in (t j)..(t (j + 1)), φ u‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1), η * Δ := Finset.sum_le_sum hterm_bound
      _ = ((K + 1 : ℕ) : ℝ) * (η * Δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = η * (((K + 1 : ℕ) : ℝ) * Δ) := by ring
      _ = η * (b - a) := by
          congr 1
          dsimp only [Δ]
          push_cast
          exact mul_div_cancel₀ _ hn_pos.ne'
  have hlt_ε : η * (b - a) < ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlen_pos, mul_add, mul_one]
    linarith
  exact lt_of_le_of_lt hle_sum hlt_ε

private lemma gridRiemannSum_tendsto_integral (G : ℝ → ℝ) (F : Fin N_grid → ℝ → ℝ)
    (hF_cont : ∀ i, Continuous (F i))
    (hGF : ∀ i : Fin N_grid, ∀ u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ), G u = F i u) :
    Filter.Tendsto
      (fun K : ℕ =>
        ∑ p : Fin N_grid × Fin (K + 1), duStep K p.1 * F p.1 (uSample K p.1 p.2))
      Filter.atTop (nhds (∫ u in (0 : ℝ)..8, G u)) := by
  rw [integral_zero_eight_piecewise_grid G F hF_cont hGF]
  have hsum := tendsto_sum_univ fun i : Fin N_grid =>
    leftRiemannSum_tendsto_intervalIntegral
      (uGrid_strictMono.monotone (Fin.castSucc_le_succ i))
      (hF_cont i).continuousOn
  refine hsum.congr fun K => ?_
  exact (Fintype.sum_prod_type
    (fun p : Fin N_grid × Fin (K + 1) => duStep K p.1 * F p.1 (uSample K p.1 p.2))).symm

theorem finite_ensemble_step {d m : ℕ} (P : ProfileData) (δ : ℝ) (D : DensityEnsemble d)
    (w : Fin d → ℝ) (hw : SatisfiesInvariant P δ D w)
    (Z : Fin m → Fin d → ℝ) (hZ : ∀ r : Fin m, SatisfiesInvariant P δ D (Z r)) :
    ∃ (D' : DensityEnsemble d) (tr : EnsembleTransition D.toEnsemble D'.toEnsemble w),
      δ < avgT tr ∧ avgL tr - avgT tr < δ ∧ ∀ r : Fin m, SatisfiesInvariant P δ D' (Z r) := by
  let rawCoeff (K : ℕ) : RawChild K → ℝ := fun c =>
    match c with
    | some p => duStep K p.1
    | none => 1
  let rawDensity (K : ℕ) (a : D.Idx) : RawChild K → (Fin d → ℝ) → ℝ := fun c =>
    match c with
    | some p => matchedDilateOn P p.1 w (uSample K p.1 p.2) (D.density a)
    | none => weightedErode P w 8 (D.density a)
  let rawT (K : ℕ) : RawChild K → ℝ := fun c =>
    match c with
    | some p => P.TFun (uSample K p.1 p.2)
    | none => P.TFun 8
  let rawL (K : ℕ) : RawChild K → ℝ := fun c =>
    match c with
    | some p => P.LVal p.1
    | none => 0
  let rawWeight (K : ℕ) (a : D.Idx) (c : RawChild K) : ℝ :=
    rawCoeff K c * mass (rawDensity K a c)
  let S (K : ℕ) (a : D.Idx) : ℝ :=
    ∑ c : RawChild K, rawWeight K a c
  have hrawCoeff_pos : ∀ (K : ℕ) (c : RawChild K), 0 < rawCoeff K c := fun K c =>
    match c with
    | some p => duStep_pos K p.1
    | none => zero_lt_one
  have hrawDensity_adm : ∀ (K : ℕ) (a : D.Idx) (c : RawChild K),
      Admissible (rawDensity K a c) := fun K a c =>
    match c with
    | some p => admissible_matchedDilateOn P p.1 w (uSample K p.1 p.2) (D.admissible a)
    | none => admissible_weightedErode P w 8 (D.admissible a)
  have hrawDensity_even : ∀ (K : ℕ) (a : D.Idx) (c : RawChild K),
      EvenFun (rawDensity K a c) := fun K a c =>
    match c with
    | some p => evenFun_matchedDilateOn P p.1 w (uSample K p.1 p.2) (D.admissible a) (D.even a)
    | none => evenFun_weightedErode P w 8 (D.admissible a) (D.even a)
  have hrawT_nonneg : ∀ (K : ℕ) (c : RawChild K), 0 ≤ rawT K c := fun K c =>
    match c with
    | some p => TFun_nonneg P (uSample K p.1 p.2)
    | none => TFun_nonneg P 8
  have hrawL_nonneg : ∀ (K : ℕ) (c : RawChild K), 0 ≤ rawL K c := fun K c =>
    match c with
    | some p => LVal_nonneg P p.1
    | none => le_rfl
  have hrawWeight_nonneg : ∀ (K : ℕ) (a : D.Idx) (c : RawChild K),
      0 ≤ rawWeight K a c := fun K a c =>
    mul_nonneg (hrawCoeff_pos K c).le (mass_nonneg (hrawDensity_adm K a c))
  have hrawDensity_supp : ∀ (K : ℕ) (a : D.Idx) (c : RawChild K),
      ∀ y ∈ suppBody (rawDensity K a c),
        ∃ s : ℝ, |s| ≤ rawL K c ∧ ∀ t : ℝ, |t| ≤ rawT K c →
          y + s • w + t • w ∈ suppBody (D.density a) := by
    intro K a c y hy
    cases c with
    | none =>
        exact endpoint_support_contain P w (D.admissible a) y hy
    | some p =>
        exact matchedDilateOn_support_contain P p.1 w (uSample_nonneg K p.1 p.2)
          (D.admissible a) y hy
  let avgT_K (K : ℕ) : ℝ :=
    ∑ a : D.Idx, (D.weight a / S K a) * ∑ c : RawChild K, rawWeight K a c * rawT K c
  let avgL_K (K : ℕ) : ℝ :=
    ∑ a : D.Idx, (D.weight a / S K a) * ∑ c : RawChild K, rawWeight K a c * rawL K c
  let F_K (r : Fin m) (K : ℕ) : ℝ :=
    ∑ a : D.Idx, (D.weight a / S K a) *
      ∑ c : RawChild K, rawCoeff K c * potentialF P (Z r) (rawDensity K a c)
  let G_K (r : Fin m) (K : ℕ) : ℝ :=
    ∑ a : D.Idx, (D.weight a / S K a) *
      ∑ c : RawChild K, rawCoeff K c * potentialG P (Z r) (rawDensity K a c)
  have hS_lim : ∀ a : D.Idx, Filter.Tendsto (fun K => S K a) Filter.atTop (nhds 1) := by
    intro a
    have hgrid := gridRiemannSum_tendsto_integral
      (fun u => mass (matchedDilate P w u (D.density a)))
      (fun i u => mass (matchedDilateOn P i w u (D.density a)))
      (fun i => mass_matchedDilateOn_continuous P i w (D.admissible a))
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu (D.density a)])
    have hsum := hgrid.add (tendsto_const_nhds (x := erosionMass P w (D.density a) 8))
    rw [exact_mass_preservation P w (D.admissible a), D.mass_eq_one a] at hsum
    refine hsum.congr fun K => ?_
    dsimp only [S]
    rw [Fintype.sum_option]
    dsimp only [rawWeight, rawCoeff, rawDensity, erosionMass]
    rw [one_mul, add_comm]
  have h_w_div_S : ∀ a : D.Idx,
      Filter.Tendsto (fun K => D.weight a / S K a) Filter.atTop (nhds (D.weight a)) := by
    intro a
    have h := (tendsto_const_nhds (x := D.weight a)).div (hS_lim a) one_ne_zero
    rwa [div_one] at h
  have hT_lim : Filter.Tendsto avgT_K Filter.atTop
      (nhds (∑ a : D.Idx, D.weight a * potentialF P w (D.density a))) := by
    refine tendsto_sum_univ fun a => (h_w_div_S a).mul ?_
    have hgrid := gridRiemannSum_tendsto_integral
      (fun u => P.TFun u * mass (matchedDilate P w u (D.density a)))
      (fun i u => P.TFun u * mass (matchedDilateOn P i w u (D.density a)))
      (fun i => (TFun_continuous P).mul (mass_matchedDilateOn_continuous P i w (D.admissible a)))
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu (D.density a)])
    have hsum := hgrid.add (tendsto_const_nhds (x := P.TFun 8 * erosionMass P w (D.density a) 8))
    rw [← potentialF_self_eq P w (D.admissible a)] at hsum
    refine hsum.congr fun K => ?_
    rw [Fintype.sum_option]
    dsimp only [rawWeight, rawCoeff, rawDensity, rawT, erosionMass]
    rw [one_mul, mul_comm (mass (weightedErode P w 8 (D.density a))) (P.TFun 8), add_comm]
    exact congrArg (P.TFun 8 * mass (weightedErode P w 8 (D.density a)) + ·)
      (Finset.sum_congr rfl fun p _ => by ring)
  have hL_lim : Filter.Tendsto avgL_K Filter.atTop
      (nhds (∑ a : D.Idx, D.weight a * potentialG P w (D.density a))) := by
    refine tendsto_sum_univ fun a => (h_w_div_S a).mul ?_
    have hgrid := gridRiemannSum_tendsto_integral
      (fun u => dilationFun P u * mass (matchedDilate P w u (D.density a)))
      (fun i u => P.LVal i * mass (matchedDilateOn P i w u (D.density a)))
      (fun i => continuous_const.mul (mass_matchedDilateOn_continuous P i w (D.admissible a)))
      (fun i u hu => by
        dsimp only [dilationFun]
        rw [timeIntervalIdx_eq_of_mem_Ico hu, matchedDilate_eq_on_Ico P i w hu (D.density a)])
    rw [← potentialG_self_eq P w (D.admissible a)] at hgrid
    refine hgrid.congr fun K => ?_
    rw [Fintype.sum_option]
    dsimp only [rawWeight, rawCoeff, rawDensity, rawL]
    rw [mul_zero, zero_add]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hLT_lim : Filter.Tendsto (fun K => avgL_K K - avgT_K K) Filter.atTop
      (nhds (∑ a : D.Idx,
        D.weight a * (potentialG P w (D.density a) - potentialF P w (D.density a)))) := by
    have hsub := hL_lim.sub hT_lim
    have heq :
        (∑ a : D.Idx, D.weight a * potentialG P w (D.density a)) -
            ∑ a : D.Idx, D.weight a * potentialF P w (D.density a) =
          ∑ a : D.Idx,
            D.weight a * (potentialG P w (D.density a) - potentialF P w (D.density a)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rwa [heq] at hsub
  let F_lim (r : Fin m) (a : D.Idx) : ℝ :=
    (∫ u in (0 : ℝ)..8, potentialF P (Z r) (matchedDilate P w u (D.density a))) +
      potentialF P (Z r) (weightedErode P w 8 (D.density a))
  let G_lim (r : Fin m) (a : D.Idx) : ℝ :=
    (∫ u in (0 : ℝ)..8, potentialG P (Z r) (matchedDilate P w u (D.density a))) +
      potentialG P (Z r) (weightedErode P w 8 (D.density a))
  have hF_lim : ∀ r : Fin m, Filter.Tendsto (F_K r) Filter.atTop
      (nhds (∑ a : D.Idx, D.weight a * F_lim r a)) := by
    intro r
    refine tendsto_sum_univ fun a => (h_w_div_S a).mul ?_
    have hgrid := gridRiemannSum_tendsto_integral
      (fun u => potentialF P (Z r) (matchedDilate P w u (D.density a)))
      (fun i u => potentialF P (Z r) (matchedDilateOn P i w u (D.density a)))
      (fun i => potentialF_matchedDilateOn_continuous P i w (Z r) (D.admissible a))
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu (D.density a)])
    have hsum := hgrid.add
      (tendsto_const_nhds (x := potentialF P (Z r) (weightedErode P w 8 (D.density a))))
    refine hsum.congr fun K => ?_
    rw [Fintype.sum_option]
    dsimp only [rawCoeff, rawDensity]
    rw [one_mul, add_comm]
  have hG_lim : ∀ r : Fin m, Filter.Tendsto (G_K r) Filter.atTop
      (nhds (∑ a : D.Idx, D.weight a * G_lim r a)) := by
    intro r
    refine tendsto_sum_univ fun a => (h_w_div_S a).mul ?_
    have hgrid := gridRiemannSum_tendsto_integral
      (fun u => potentialG P (Z r) (matchedDilate P w u (D.density a)))
      (fun i u => potentialG P (Z r) (matchedDilateOn P i w u (D.density a)))
      (fun i => potentialG_matchedDilateOn_continuous P i w (Z r) (D.admissible a))
      (fun i u hu => by rw [matchedDilate_eq_on_Ico P i w hu (D.density a)])
    have hsum := hgrid.add
      (tendsto_const_nhds (x := potentialG P (Z r) (weightedErode P w 8 (D.density a))))
    refine hsum.congr fun K => ?_
    rw [Fintype.sum_option]
    dsimp only [rawCoeff, rawDensity]
    rw [one_mul, add_comm]
  have hGF_lim : ∀ r : Fin m, Filter.Tendsto (fun K => G_K r K - F_K r K) Filter.atTop
      (nhds ((∑ a : D.Idx, D.weight a * G_lim r a) -
        ∑ a : D.Idx, D.weight a * F_lim r a)) :=
    fun r => (hG_lim r).sub (hF_lim r)
  have hF_lim_gt : ∀ r : Fin m, δ < ∑ a : D.Idx, D.weight a * F_lim r a := fun r =>
    lt_of_lt_of_le (hZ r).1 <| Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (potentialF_propagation P w (Z r) (D.admissible a))
        (D.weight_nonneg a)
  have hGF_lim_lt : ∀ r : Fin m,
      (∑ a : D.Idx, D.weight a * G_lim r a) - (∑ a : D.Idx, D.weight a * F_lim r a) < δ := by
    intro r
    rw [← Finset.sum_sub_distrib]
    refine lt_of_le_of_lt ?_ (hZ r).2
    refine Finset.sum_le_sum fun a _ => ?_
    have hsub_eq : D.weight a * G_lim r a - D.weight a * F_lim r a =
        D.weight a * (G_lim r a - F_lim r a) := by ring
    rw [hsub_eq]
    refine mul_le_mul_of_nonneg_left ?_ (D.weight_nonneg a)
    exact sub_le_sub (potentialG_propagation P w (Z r) (D.admissible a))
      (potentialF_propagation P w (Z r) (D.admissible a))
  have h_ev_S : ∀ᶠ K in Filter.atTop, ∀ a : D.Idx, 0 < S K a :=
    Filter.eventually_all.mpr fun a => (hS_lim a).eventually (Ioi_mem_nhds zero_lt_one)
  have h_ev_T : ∀ᶠ K in Filter.atTop, δ < avgT_K K :=
    hT_lim.eventually (Ioi_mem_nhds hw.1)
  have h_ev_LT : ∀ᶠ K in Filter.atTop, avgL_K K - avgT_K K < δ :=
    hLT_lim.eventually (Iio_mem_nhds hw.2)
  have h_ev_F : ∀ᶠ K in Filter.atTop, ∀ r : Fin m, δ < F_K r K :=
    Filter.eventually_all.mpr fun r => (hF_lim r).eventually (Ioi_mem_nhds (hF_lim_gt r))
  have h_ev_GF : ∀ᶠ K in Filter.atTop, ∀ r : Fin m, G_K r K - F_K r K < δ :=
    Filter.eventually_all.mpr fun r => (hGF_lim r).eventually (Iio_mem_nhds (hGF_lim_lt r))
  obtain ⟨K, hS_pos, hT_gt, hLT_lt, hF_gt, hGF_lt⟩ :=
    (h_ev_S.and (h_ev_T.and (h_ev_LT.and (h_ev_F.and h_ev_GF)))).exists
  classical
  let ChildIdx : Type := { p : D.Idx × RawChild K // 0 < mass (rawDensity K p.1 p.2) }
  let weight' (b : ChildIdx) : ℝ :=
    D.weight b.1.1 * (rawWeight K b.1.1 b.1.2 / S K b.1.1)
  let density' (b : ChildIdx) (y : Fin d → ℝ) : ℝ :=
    (mass (rawDensity K b.1.1 b.1.2))⁻¹ * rawDensity K b.1.1 b.1.2 y
  let D' : DensityEnsemble d :=
    { Idx := ChildIdx
      fintype := Subtype.fintype _
      weight := weight'
      density := density'
      weight_nonneg := fun b =>
        mul_nonneg (D.weight_nonneg b.1.1)
          (div_nonneg (hrawWeight_nonneg K b.1.1 b.1.2) (hS_pos b.1.1).le)
      sum_weight := by
        calc
          ∑ b : ChildIdx, weight' b
            = ∑ p : D.Idx × RawChild K,
                if 0 < mass (rawDensity K p.1 p.2) then
                  D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1)
                else 0 :=
              sum_subtype_eq_sum_if
                (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
                (fun p => D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1))
          _ = ∑ p : D.Idx × RawChild K,
                D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hp : 0 < mass (rawDensity K p.1 p.2)
              · exact ite_eq_left hp
              · rw [ite_eq_right hp]
                have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
                  le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
                simp only [rawWeight, hm0, mul_zero, zero_div]
          _ = ∑ a : D.Idx, ∑ c : RawChild K,
                D.weight a * (rawWeight K a c / S K a) :=
              Fintype.sum_prod_type _
          _ = ∑ a : D.Idx, D.weight a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_div]
              change D.weight a * (S K a / S K a) = D.weight a
              rw [div_self (hS_pos a).ne', mul_one]
          _ = 1 := D.sum_weight
      admissible := fun b =>
        admissible_smul (inv_nonneg.mpr b.2.le) (hrawDensity_adm K b.1.1 b.1.2)
      even := fun b y => by
        dsimp only [density']
        rw [hrawDensity_even K b.1.1 b.1.2 y]
      mass_eq_one := fun b => by
        dsimp only [density']
        rw [mass_smul, inv_mul_cancel₀ b.2.ne'] }
  let tr : EnsembleTransition D.toEnsemble D'.toEnsemble w :=
    { parentMap := fun b => b.1.1
      T := fun b => rawT K b.1.2
      L := fun b => rawL K b.1.2
      T_nonneg := fun b => hrawT_nonneg K b.1.2
      L_nonneg := fun b => hrawL_nonneg K b.1.2
      marginal_eq := fun (a : D.Idx) => by
        have hsub := sum_subtype_eq_sum_if
          (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
          (fun p => if p.1 = a then D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1) else 0)
        calc
          ∑ b ∈ Finset.univ.filter (fun b : ChildIdx => b.1.1 = a), weight' b
            = ∑ b : ChildIdx,
                if b.1.1 = a then
                  D.weight b.1.1 * (rawWeight K b.1.1 b.1.2 / S K b.1.1)
                else 0 := by
                rw [Finset.sum_filter]
          _ = ∑ p : D.Idx × RawChild K,
                if 0 < mass (rawDensity K p.1 p.2) then
                  (if p.1 = a then D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1) else 0)
                else 0 := hsub
          _ = ∑ p : D.Idx × RawChild K,
                if p.1 = a then D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1) else 0 := by
                refine Finset.sum_congr rfl fun p _ => ?_
                by_cases hp : 0 < mass (rawDensity K p.1 p.2)
                · exact ite_eq_left hp
                · rw [ite_eq_right hp]
                  have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
                    le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
                  by_cases ha : p.1 = a
                  · rw [ite_eq_left ha]
                    simp only [rawWeight, hm0, mul_zero, zero_div]
                  · rw [ite_eq_right ha]
          _ = ∑ a' : D.Idx, ∑ c : RawChild K,
                if a' = a then D.weight a' * (rawWeight K a' c / S K a') else 0 :=
                Fintype.sum_prod_type _
          _ = ∑ a' : D.Idx,
                if a' = a then
                  ∑ c : RawChild K, D.weight a * (rawWeight K a c / S K a)
                else 0 := by
                refine Finset.sum_congr rfl fun a' _ => ?_
                by_cases ha' : a' = a
                · rw [ite_eq_left ha']
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [ite_eq_left ha', ha']
                · rw [ite_eq_right ha']
                  exact Finset.sum_eq_zero fun c _ => ite_eq_right ha'
          _ = ∑ c : RawChild K, D.weight a * (rawWeight K a c / S K a) := by
                rw [Finset.sum_eq_single a]
                · exact ite_eq_left rfl
                · intro a' _ ha'
                  exact ite_eq_right ha'
                · intro h
                  exact absurd (Finset.mem_univ a) h
          _ = D.weight a * ((∑ c : RawChild K, rawWeight K a c) / S K a) := by
                rw [← Finset.mul_sum, ← Finset.sum_div]
          _ = D.weight a := by
                change D.weight a * (S K a / S K a) = D.weight a
                rw [div_self (hS_pos a).ne', mul_one]
      support_contain := fun b y hy => by
        have hy' : y ∈ suppBody (rawDensity K b.1.1 b.1.2) := by
          change y ∈ suppBody (fun z => (mass (rawDensity K b.1.1 b.1.2))⁻¹ *
            rawDensity K b.1.1 b.1.2 z) at hy
          rwa [suppBody_smul_pos (inv_pos.mpr b.2) (rawDensity K b.1.1 b.1.2)] at hy
        exact hrawDensity_supp K b.1.1 b.1.2 y hy' }
  have havgT_eq : avgT tr = avgT_K K := by
    unfold avgT
    change ∑ b : ChildIdx, weight' b * rawT K b.1.2 = avgT_K K
    calc
      ∑ b : ChildIdx, weight' b * rawT K b.1.2
        = ∑ p : D.Idx × RawChild K,
            if 0 < mass (rawDensity K p.1 p.2) then
              (D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1)) * rawT K p.2
            else 0 :=
          sum_subtype_eq_sum_if
            (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
            (fun p => (D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1)) * rawT K p.2)
      _ = ∑ p : D.Idx × RawChild K,
            (D.weight p.1 / S K p.1) * (rawWeight K p.1 p.2 * rawT K p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : 0 < mass (rawDensity K p.1 p.2)
          · rw [ite_eq_left hp]
            ring
          · rw [ite_eq_right hp]
            have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
              le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
            simp only [rawWeight, hm0, mul_zero, zero_mul]
      _ = ∑ a : D.Idx, ∑ c : RawChild K,
            (D.weight a / S K a) * (rawWeight K a c * rawT K c) :=
          Fintype.sum_prod_type _
      _ = ∑ a : D.Idx, (D.weight a / S K a) * ∑ c : RawChild K, rawWeight K a c * rawT K c := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
  have havgL_eq : avgL tr = avgL_K K := by
    unfold avgL
    change ∑ b : ChildIdx, weight' b * rawL K b.1.2 = avgL_K K
    calc
      ∑ b : ChildIdx, weight' b * rawL K b.1.2
        = ∑ p : D.Idx × RawChild K,
            if 0 < mass (rawDensity K p.1 p.2) then
              (D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1)) * rawL K p.2
            else 0 :=
          sum_subtype_eq_sum_if
            (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
            (fun p => (D.weight p.1 * (rawWeight K p.1 p.2 / S K p.1)) * rawL K p.2)
      _ = ∑ p : D.Idx × RawChild K,
            (D.weight p.1 / S K p.1) * (rawWeight K p.1 p.2 * rawL K p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : 0 < mass (rawDensity K p.1 p.2)
          · rw [ite_eq_left hp]
            ring
          · rw [ite_eq_right hp]
            have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
              le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
            simp only [rawWeight, hm0, mul_zero, zero_mul]
      _ = ∑ a : D.Idx, ∑ c : RawChild K,
            (D.weight a / S K a) * (rawWeight K a c * rawL K c) :=
          Fintype.sum_prod_type _
      _ = ∑ a : D.Idx, (D.weight a / S K a) * ∑ c : RawChild K, rawWeight K a c * rawL K c := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
  have hF_eq : ∀ r : Fin m,
      ∑ b : ChildIdx, D'.weight b * potentialF P (Z r) (D'.density b) = F_K r K := by
    intro r
    change ∑ b : ChildIdx, weight' b * potentialF P (Z r) (density' b) = F_K r K
    calc
      ∑ b : ChildIdx, weight' b * potentialF P (Z r) (density' b)
        = ∑ b : ChildIdx,
            (D.weight b.1.1 / S K b.1.1) *
              (rawCoeff K b.1.2 * potentialF P (Z r) (rawDensity K b.1.1 b.1.2)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [weight', density', rawWeight]
          rw [potentialF_smul P (Z r) (inv_nonneg.mpr b.2.le) (rawDensity K b.1.1 b.1.2)]
          have hne : mass (rawDensity K b.1.1 b.1.2) ≠ 0 := b.2.ne'
          calc
            D.weight b.1.1 * (rawCoeff K b.1.2 * mass (rawDensity K b.1.1 b.1.2) / S K b.1.1) *
                ((mass (rawDensity K b.1.1 b.1.2))⁻¹ *
                  potentialF P (Z r) (rawDensity K b.1.1 b.1.2))
              = (D.weight b.1.1 / S K b.1.1) *
                  (rawCoeff K b.1.2 *
                    (mass (rawDensity K b.1.1 b.1.2) * (mass (rawDensity K b.1.1 b.1.2))⁻¹) *
                    potentialF P (Z r) (rawDensity K b.1.1 b.1.2)) := by ring
            _ = (D.weight b.1.1 / S K b.1.1) *
                  (rawCoeff K b.1.2 * potentialF P (Z r) (rawDensity K b.1.1 b.1.2)) := by
                rw [mul_inv_cancel₀ hne, mul_one]
      _ = ∑ p : D.Idx × RawChild K,
            if 0 < mass (rawDensity K p.1 p.2) then
              (D.weight p.1 / S K p.1) *
                (rawCoeff K p.2 * potentialF P (Z r) (rawDensity K p.1 p.2))
            else 0 :=
          sum_subtype_eq_sum_if
            (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
            (fun p => (D.weight p.1 / S K p.1) *
              (rawCoeff K p.2 * potentialF P (Z r) (rawDensity K p.1 p.2)))
      _ = ∑ p : D.Idx × RawChild K,
            (D.weight p.1 / S K p.1) *
              (rawCoeff K p.2 * potentialF P (Z r) (rawDensity K p.1 p.2)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : 0 < mass (rawDensity K p.1 p.2)
          · exact ite_eq_left hp
          · rw [ite_eq_right hp]
            have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
              le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
            have hf0 : rawDensity K p.1 p.2 = fun _ => 0 :=
              funext (eq_zero_of_admissible_mass_zero (hrawDensity_adm K p.1 p.2) hm0)
            rw [hf0, potentialF_zero, mul_zero, mul_zero]
      _ = ∑ a : D.Idx, ∑ c : RawChild K,
            (D.weight a / S K a) *
              (rawCoeff K c * potentialF P (Z r) (rawDensity K a c)) :=
          Fintype.sum_prod_type _
      _ = ∑ a : D.Idx, (D.weight a / S K a) *
            ∑ c : RawChild K, rawCoeff K c * potentialF P (Z r) (rawDensity K a c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
  have hG_eq : ∀ r : Fin m,
      ∑ b : ChildIdx, D'.weight b * potentialG P (Z r) (D'.density b) = G_K r K := by
    intro r
    change ∑ b : ChildIdx, weight' b * potentialG P (Z r) (density' b) = G_K r K
    calc
      ∑ b : ChildIdx, weight' b * potentialG P (Z r) (density' b)
        = ∑ b : ChildIdx,
            (D.weight b.1.1 / S K b.1.1) *
              (rawCoeff K b.1.2 * potentialG P (Z r) (rawDensity K b.1.1 b.1.2)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          dsimp only [weight', density', rawWeight]
          rw [potentialG_smul P (Z r) (inv_nonneg.mpr b.2.le) (rawDensity K b.1.1 b.1.2)]
          have hne : mass (rawDensity K b.1.1 b.1.2) ≠ 0 := b.2.ne'
          calc
            D.weight b.1.1 * (rawCoeff K b.1.2 * mass (rawDensity K b.1.1 b.1.2) / S K b.1.1) *
                ((mass (rawDensity K b.1.1 b.1.2))⁻¹ *
                  potentialG P (Z r) (rawDensity K b.1.1 b.1.2))
              = (D.weight b.1.1 / S K b.1.1) *
                  (rawCoeff K b.1.2 *
                    (mass (rawDensity K b.1.1 b.1.2) * (mass (rawDensity K b.1.1 b.1.2))⁻¹) *
                    potentialG P (Z r) (rawDensity K b.1.1 b.1.2)) := by ring
            _ = (D.weight b.1.1 / S K b.1.1) *
                  (rawCoeff K b.1.2 * potentialG P (Z r) (rawDensity K b.1.1 b.1.2)) := by
                rw [mul_inv_cancel₀ hne, mul_one]
      _ = ∑ p : D.Idx × RawChild K,
            if 0 < mass (rawDensity K p.1 p.2) then
              (D.weight p.1 / S K p.1) *
                (rawCoeff K p.2 * potentialG P (Z r) (rawDensity K p.1 p.2))
            else 0 :=
          sum_subtype_eq_sum_if
            (fun p : D.Idx × RawChild K => 0 < mass (rawDensity K p.1 p.2))
            (fun p => (D.weight p.1 / S K p.1) *
              (rawCoeff K p.2 * potentialG P (Z r) (rawDensity K p.1 p.2)))
      _ = ∑ p : D.Idx × RawChild K,
            (D.weight p.1 / S K p.1) *
              (rawCoeff K p.2 * potentialG P (Z r) (rawDensity K p.1 p.2)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : 0 < mass (rawDensity K p.1 p.2)
          · exact ite_eq_left hp
          · rw [ite_eq_right hp]
            have hm0 : mass (rawDensity K p.1 p.2) = 0 :=
              le_antisymm (not_lt.mp hp) (mass_nonneg (hrawDensity_adm K p.1 p.2))
            have hf0 : rawDensity K p.1 p.2 = fun _ => 0 :=
              funext (eq_zero_of_admissible_mass_zero (hrawDensity_adm K p.1 p.2) hm0)
            rw [hf0, potentialG_zero, mul_zero, mul_zero]
      _ = ∑ a : D.Idx, ∑ c : RawChild K,
            (D.weight a / S K a) *
              (rawCoeff K c * potentialG P (Z r) (rawDensity K a c)) :=
          Fintype.sum_prod_type _
      _ = ∑ a : D.Idx, (D.weight a / S K a) *
            ∑ c : RawChild K, rawCoeff K c * potentialG P (Z r) (rawDensity K a c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
  refine ⟨D', tr, ?_, ?_, fun r => ⟨?_, ?_⟩⟩
  · rw [havgT_eq]
    exact hT_gt
  · rw [havgL_eq, havgT_eq]
    exact hLT_lt
  · rw [hF_eq r]
    exact hF_gt r
  · have hdiff :
        ∑ b : ChildIdx, D'.weight b * (potentialG P (Z r) (D'.density b) -
            potentialF P (Z r) (D'.density b)) = G_K r K - F_K r K := by
      calc
        ∑ b : ChildIdx, D'.weight b * (potentialG P (Z r) (D'.density b) -
            potentialF P (Z r) (D'.density b))
          = ∑ b : ChildIdx, (D'.weight b * potentialG P (Z r) (D'.density b) -
              D'.weight b * potentialF P (Z r) (D'.density b)) :=
            Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ b : ChildIdx, D'.weight b * potentialG P (Z r) (D'.density b)) -
              ∑ b : ChildIdx, D'.weight b * potentialF P (Z r) (D'.density b) :=
            Finset.sum_sub_distrib _ _
        _ = G_K r K - F_K r K := by rw [hG_eq r, hF_eq r]
    rw [hdiff]
    exact hGF_lt r

end KomlosConjecture.Propagation.FiniteEnsemble

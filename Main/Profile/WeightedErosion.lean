import Main.Analysis.LogConcave
import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Grid.ProfileTable
import Main.Analysis.Operators
import Main.Analysis.Variation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Profile.WeightedErosion

open MeasureTheory
open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Analysis.Operators
open KomlosConjecture.Analysis.Variation

noncomputable def erodeStep {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    (j : Fin M_grid) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  erode (rGrid j) (P.aFun j u) w g

noncomputable def erodeProfile {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  (List.finRange M_grid).foldr (erodeStep P w u) f

noncomputable def weightedErode {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  Real.exp (-u) * erodeProfile P w u f y

def erodeBox (P : ProfileData) (u : ℝ) : Set (Fin M_grid → ℝ) :=
  {s | ∀ j, |s j| ≤ P.aFun j u}

noncomputable def erosionMass {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (u : ℝ) : ℝ :=
  mass (weightedErode P w u f)

noncomputable def erosionDerivRhs {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    (i : Fin N_grid) (f : (Fin d → ℝ) → ℝ) (u : ℝ) : ℝ :=
  -(erosionMass P w f u +
    ∑ j : Fin M_grid, P.cVal i j * symmVar (rGrid j) w (weightedErode P w u f))

private lemma continuous_sum_univ {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {g : ι → X → ℝ} (hg : ∀ j, Continuous (g j)) :
    Continuous (fun x => ∑ j : ι, g j x) := by
  have h : ∀ s : Finset ι, Continuous (fun x => ∑ j ∈ s, g j x) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
    | @insert a s ha ih =>
        have heq : (fun x => ∑ j ∈ insert a s, g j x) = fun x => g a x + ∑ j ∈ s, g j x := by
          ext x
          exact Finset.sum_insert ha
        rw [heq]
        exact (hg a).add ih
  exact h Finset.univ

private lemma abs_sum_univ_le {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    |∑ j : ι, g j| ≤ ∑ j : ι, |g j| := by
  have h : ∀ s : Finset ι, |∑ j ∈ s, g j| ≤ ∑ j ∈ s, |g j| := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, abs_zero, le_rfl]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact le_trans (abs_add_le _ _) (add_le_add le_rfl ih)
  exact h Finset.univ

private lemma abs_abs_sub_abs_le (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
  rw [abs_le]
  constructor
  · have h := abs_add_le x (y - x)
    simp only [add_sub_cancel] at h
    linarith [abs_sub_comm x y]
  · have h := abs_add_le y (x - y)
    simp only [add_sub_cancel] at h
    linarith

private lemma list_map_congr {α β : Type*} {φ ψ : α → β} :
    ∀ l : List α, (∀ x ∈ l, φ x = ψ x) → l.map φ = l.map ψ
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.map_cons]
      congr 1
      · exact h x (List.mem_cons.mpr (Or.inl rfl))
      · exact list_map_congr l fun y hy => h y (List.mem_cons.mpr (Or.inr hy))

private lemma foldr_erode_congr {d : ℕ} (w : Fin d → ℝ) {a b : Fin M_grid → ℝ}
    (hab : ∀ j, a j = b j) (l : List (Fin M_grid)) (f : (Fin d → ℝ) → ℝ) :
    l.foldr (fun j g => erode (rGrid j) (a j) w g) f =
      l.foldr (fun j g => erode (rGrid j) (b j) w g) f := by
  induction l with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldr_cons, hab j, ih]

private lemma continuous_foldr_erode {d : ℕ} (w : Fin d → ℝ) {a : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid)) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (l.foldr (fun j g => erode (rGrid j) (a j) w g) f) := by
  induction l with
  | nil => exact hf
  | cons j l' ih => exact continuous_erode (ha j) w ih

private lemma nonneg_foldr_erode {d : ℕ} (w : Fin d → ℝ) (a : Fin M_grid → ℝ)
    (l : List (Fin M_grid)) {f : (Fin d → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    0 ≤ l.foldr (fun j g => erode (rGrid j) (a j) w g) f y := by
  induction l generalizing y with
  | nil => exact hf y
  | cons j l' ih => exact erode_nonneg ih y

private lemma admissible_foldr_erode {d : ℕ} (w : Fin d → ℝ) {a : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid)) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Admissible (l.foldr (fun j g => erode (rGrid j) (a j) w g) f) := by
  induction l with
  | nil => exact hf
  | cons j l' ih => exact admissible_erode (ha j) w ih

private lemma evenFun_foldr_erode {d : ℕ} (w : Fin d → ℝ) (a : Fin M_grid → ℝ)
    (l : List (Fin M_grid)) {f : (Fin d → ℝ) → ℝ} (hf : EvenFun f) :
    EvenFun (l.foldr (fun j g => erode (rGrid j) (a j) w g) f) := by
  induction l with
  | nil => exact hf
  | cons j l' ih => exact evenFun_erode (rGrid j) (a j) w ih

private lemma foldr_erode_eq_zero_of_compl {d : ℕ} (w : Fin d → ℝ) {a : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid)) {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hsupp : ∀ y ∉ K, f y = 0) :
    ∀ y ∉ K, l.foldr (fun j g => erode (rGrid j) (a j) w g) f y = 0 := by
  induction l with
  | nil => exact hsupp
  | cons j l' ih =>
      intro y hy
      exact erode_eq_zero_of_compl (ha j) w (nonneg_foldr_erode w a l' hf_nn) ih hy

private lemma foldr_erode_mono {d : ℕ} (w : Fin d → ℝ) (a : Fin M_grid → ℝ)
    (l : List (Fin M_grid)) {f g : (Fin d → ℝ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hfg : ∀ y, f y ≤ g y) (y : Fin d → ℝ) :
    l.foldr (fun j h => erode (rGrid j) (a j) w h) f y ≤
      l.foldr (fun j h => erode (rGrid j) (a j) w h) g y := by
  induction l generalizing y with
  | nil => exact hfg y
  | cons j l' ih =>
      exact erode_mono (rGrid j) (a j) w (nonneg_foldr_erode w a l' hf_nn) ih y

private lemma foldr_erode_smul {d : ℕ} (w : Fin d → ℝ) (a : Fin M_grid → ℝ)
    (l : List (Fin M_grid)) {c : ℝ} (hc : 0 ≤ c) (f : (Fin d → ℝ) → ℝ) :
    l.foldr (fun j g => erode (rGrid j) (a j) w g) (fun z => c * f z) =
      fun y => c * l.foldr (fun j g => erode (rGrid j) (a j) w g) f y := by
  induction l with
  | nil => rfl
  | cons j l' ih =>
      ext y
      simp only [List.foldr_cons]
      rw [ih]
      exact erode_smul hc (rGrid j) (a j) w _ y

private lemma foldr_erode_translate {d : ℕ} (w : Fin d → ℝ) (a : Fin M_grid → ℝ)
    (l : List (Fin M_grid)) (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    l.foldr (fun j g => erode (rGrid j) (a j) w g) (fun z => f (z + v)) =
      fun y => l.foldr (fun j g => erode (rGrid j) (a j) w g) f (y + v) := by
  induction l with
  | nil => rfl
  | cons j l' ih =>
      ext y
      simp only [List.foldr_cons]
      rw [ih]
      exact erode_translate v (rGrid j) (a j) w _ y

private lemma foldr_erode_dist_le {d : ℕ} (w : Fin d → ℝ) {a : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid)) {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε)
    (y : Fin d → ℝ) :
    |l.foldr (fun j h => erode (rGrid j) (a j) w h) f y -
        l.foldr (fun j h => erode (rGrid j) (a j) w h) g y| ≤
      Real.exp ((l.map (fun j => rGrid j * a j)).sum) * ε := by
  induction l generalizing y with
  | nil =>
      simp only [List.foldr_nil, List.map_nil, List.sum_nil, Real.exp_zero, one_mul]
      exact hε y
  | cons j l' ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have hcont_f := continuous_foldr_erode w ha l' hf
      have hcont_g := continuous_foldr_erode w ha l' hg
      have hbound := erode_dist_le (rGrid_pos j).le (ha j) w hcont_f hcont_g ih y
      calc
        |erode (rGrid j) (a j) w (l'.foldr (fun k h => erode (rGrid k) (a k) w h) f) y -
            erode (rGrid j) (a j) w (l'.foldr (fun k h => erode (rGrid k) (a k) w h) g) y|
          ≤ Real.exp (rGrid j * a j) *
              (Real.exp ((l'.map (fun k => rGrid k * a k)).sum) * ε) := hbound
        _ = Real.exp (rGrid j * a j + (l'.map (fun k => rGrid k * a k)).sum) * ε := by
            rw [← mul_assoc, ← Real.exp_add]

set_option linter.unusedVariables false in
lemma weightedErode_zero_time {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : weightedErode P w 0 f = f := by
  have hfold : ∀ l : List (Fin M_grid), l.foldr (erodeStep P w 0) f = f := by
    intro l
    induction l with
    | nil => rfl
    | cons j l' ih =>
        simp only [List.foldr_cons, erodeStep, aFun_zero, erode_zero_radius, ih]
  ext y
  simp only [weightedErode, erodeProfile, neg_zero, Real.exp_zero, one_mul]
  rw [hfold (List.finRange M_grid)]

lemma admissible_weightedErode {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Admissible (weightedErode P w u f) :=
  admissible_smul (Real.exp_nonneg (-u))
    (admissible_foldr_erode w (fun j => aFun_nonneg P j u) (List.finRange M_grid) hf)

set_option linter.unusedVariables false in
lemma evenFun_weightedErode {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (heven : EvenFun f) :
    EvenFun (weightedErode P w u f) := by
  intro y
  unfold weightedErode erodeProfile
  have hev := evenFun_foldr_erode w (fun j => P.aFun j u) (List.finRange M_grid) heven y
  change Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g) f (-y)) =
    Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g) f y)
  rw [hev]

lemma weightedErode_eq_zero_of_compl {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hsupp : ∀ y ∉ K, f y = 0) : ∀ y ∉ K, weightedErode P w u f y = 0 := by
  intro y hy
  unfold weightedErode erodeProfile
  have hfold : (List.finRange M_grid).foldr (erodeStep P w u) f y = 0 :=
    foldr_erode_eq_zero_of_compl w (fun j => aFun_nonneg P j u) (List.finRange M_grid)
      hf_nn hsupp y hy
  rw [hfold, mul_zero]

lemma weightedErode_mono {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hfg : ∀ y, f y ≤ g y) (y : Fin d → ℝ) :
    weightedErode P w u f y ≤ weightedErode P w u g y := by
  unfold weightedErode erodeProfile
  exact mul_le_mul_of_nonneg_left
    (foldr_erode_mono w (fun j => P.aFun j u) (List.finRange M_grid) hf_nn hfg y)
    (Real.exp_nonneg (-u))

lemma weightedErode_smul {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {c : ℝ} (hc : 0 ≤ c) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    weightedErode P w u (fun z => c * f z) y = c * weightedErode P w u f y := by
  unfold weightedErode erodeProfile
  have hfold := foldr_erode_smul w (fun j => P.aFun j u) (List.finRange M_grid) hc f
  change Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g)
        (fun z => c * f z) y) =
    c * (Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g) f y))
  rw [hfold]
  ring

lemma weightedErode_translate {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    weightedErode P w u (fun z => f (z + v)) y = weightedErode P w u f (y + v) := by
  unfold weightedErode erodeProfile
  have hfold := foldr_erode_translate w (fun j => P.aFun j u) (List.finRange M_grid) v f
  change Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g)
        (fun z => f (z + v)) y) =
    Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g) f (y + v))
  rw [hfold]

lemma weightedErode_dist_le {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 8) {f g : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε)
    (y : Fin d → ℝ) :
    |weightedErode P w u f y - weightedErode P w u g y| ≤
      Real.exp (∑ j : Fin M_grid, rGrid j * P.aFun j 8) * ε := by
  have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) (hε 0)
  have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)
  have hfold :
      |erodeProfile P w u f y - erodeProfile P w u g y| ≤
        Real.exp (∑ j : Fin M_grid, rGrid j * P.aFun j u) * ε := by
    have h := foldr_erode_dist_le w (fun j => aFun_nonneg P j u) (List.finRange M_grid)
      hf hg hε y
    rwa [← Fin.sum_univ_def (fun j => rGrid j * P.aFun j u)] at h
  have hsum_le :
      ∑ j : Fin M_grid, rGrid j * P.aFun j u ≤ ∑ j : Fin M_grid, rGrid j * P.aFun j 8 :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (aFun_monotone P j hu.2) (rGrid_pos j).le
  have heq : weightedErode P w u f y - weightedErode P w u g y =
      Real.exp (-u) * (erodeProfile P w u f y - erodeProfile P w u g y) := by
    unfold weightedErode
    ring
  rw [heq, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    Real.exp (-u) * |erodeProfile P w u f y - erodeProfile P w u g y|
      ≤ 1 * |erodeProfile P w u f y - erodeProfile P w u g y| :=
        mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    _ = |erodeProfile P w u f y - erodeProfile P w u g y| := one_mul _
    _ ≤ Real.exp (∑ j : Fin M_grid, rGrid j * P.aFun j u) * ε := hfold
    _ ≤ Real.exp (∑ j : Fin M_grid, rGrid j * P.aFun j 8) * ε :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) hε_nn

lemma erodeBox_isCompact (P : ProfileData) (u : ℝ) : IsCompact (erodeBox P u) := by
  have heq : erodeBox P u =
      {s : Fin M_grid → ℝ | ∀ j, s j ∈ Set.Icc (-P.aFun j u) (P.aFun j u)} := by
    ext s
    simp only [erodeBox, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [heq]
  exact isCompact_pi_infinite fun _ => isCompact_Icc

lemma erodeBox_nonempty (P : ProfileData) (u : ℝ) : (erodeBox P u).Nonempty :=
  ⟨0, fun j => by simp only [Pi.zero_apply, abs_zero]; exact aFun_nonneg P j u⟩

private def boxOf (a : Fin M_grid → ℝ) (l : List (Fin M_grid)) : Set (Fin M_grid → ℝ) :=
  {s | (∀ j ∈ l, |s j| ≤ a j) ∧ (∀ j ∉ l, s j = 0)}

private lemma zero_mem_boxOf {a : Fin M_grid → ℝ} (ha : ∀ j, 0 ≤ a j)
    (l : List (Fin M_grid)) : (0 : Fin M_grid → ℝ) ∈ boxOf a l :=
  ⟨fun j _ => by simp only [Pi.zero_apply, abs_zero]; exact ha j, fun _ _ => rfl⟩

private lemma real_sInf_mul_pos {c : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hS : S.Nonempty) (hS_nn : ∀ x ∈ S, 0 ≤ x) :
    sInf ((fun x => c * x) '' S) = c * sInf S := by
  have hB : BddBelow S := ⟨0, fun x hx => hS_nn x hx⟩
  have hB_img : BddBelow ((fun x => c * x) '' S) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg hc.le (hS_nn x hx)⟩
  refine le_antisymm ?_ ?_
  · rw [mul_comm c (sInf S), ← div_le_iff₀ hc]
    refine le_csInf hS fun x hx => (div_le_iff₀ hc).mpr ?_
    rw [mul_comm x c]
    exact csInf_le hB_img ⟨x, hx, rfl⟩
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hB hx) hc.le

private lemma sInf_image_sInf {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Nonempty) (hB : B.Nonempty) {Φ : α → β → ℝ} (hΦ : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ Φ x y) :
    sInf ((fun x => sInf ((Φ x) '' B)) '' A) =
      sInf ((fun p : α × β => Φ p.1 p.2) '' (A ×ˢ B)) := by
  obtain ⟨x₀, hx₀⟩ := hA
  obtain ⟨y₀, hy₀⟩ := hB
  have hne_prod : ((fun p : α × β => Φ p.1 p.2) '' (A ×ˢ B)).Nonempty :=
    ⟨Φ x₀ y₀, ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, rfl⟩⟩
  have hbdd_inner : ∀ x ∈ A, BddBelow ((Φ x) '' B) := fun x hx =>
    ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact hΦ x hx y hy⟩
  have hbdd_outer : BddBelow ((fun x => sInf ((Φ x) '' B)) '' A) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact Real.sInf_nonneg (by rintro _ ⟨y, hy, rfl⟩; exact hΦ x hx y hy)
  have hbdd_prod : BddBelow ((fun p : α × β => Φ p.1 p.2) '' (A ×ˢ B)) :=
    ⟨0, by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hΦ x hx y hy⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_prod ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact le_trans (csInf_le hbdd_outer ⟨x, hx, rfl⟩) (csInf_le (hbdd_inner x hx) ⟨y, hy, rfl⟩)
  · refine le_csInf ⟨_, ⟨x₀, hx₀, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf ⟨_, ⟨y₀, hy₀, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact csInf_le hbdd_prod ⟨(x, y), ⟨hx, hy⟩, rfl⟩

private lemma foldr_erode_eq_sInf_box {d : ℕ} (w : Fin d → ℝ) {a : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid)) (hl : l.Nodup)
    {f : (Fin d → ℝ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    l.foldr (fun j g => erode (rGrid j) (a j) w g) f y =
      sInf ((fun s : Fin M_grid → ℝ =>
        Real.exp ((l.map (fun j => rGrid j * |s j|)).sum) *
          f (y + (l.map s).sum • w)) '' boxOf a l) := by
  induction l generalizing y with
  | nil =>
      have himg :
          (fun s : Fin M_grid → ℝ =>
            Real.exp (([].map (fun j => rGrid j * |s j|)).sum) *
              f (y + ([].map s).sum • w)) '' boxOf a [] = {f y} := by
        ext v
        simp only [List.map_nil, List.sum_nil, Real.exp_zero, one_mul, zero_smul, add_zero,
          Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨s, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, zero_mem_boxOf ha [], rfl⟩
      rw [List.foldr_nil, himg, csInf_singleton]
  | cons j l' ih =>
      have hnodup := List.nodup_cons.mp hl
      have hj_not : j ∉ l' := hnodup.1
      have hl' : l'.Nodup := hnodup.2
      simp only [List.foldr_cons]
      have hinner : ∀ t : ℝ,
          Real.exp (rGrid j * |t|) *
            (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) (y + t • w) =
          sInf ((fun s' : Fin M_grid → ℝ =>
            Real.exp (rGrid j * |t| + (l'.map (fun k => rGrid k * |s' k|)).sum) *
              f (y + (t + (l'.map s').sum) • w)) '' boxOf a l') := by
        intro t
        rw [ih hl' (y + t • w)]
        have hbox_ne : (boxOf a l').Nonempty := ⟨0, zero_mem_boxOf ha l'⟩
        have h_im_ne :
            ((fun s' : Fin M_grid → ℝ =>
              Real.exp ((l'.map (fun k => rGrid k * |s' k|)).sum) *
                f ((y + t • w) + (l'.map s').sum • w)) '' boxOf a l').Nonempty :=
          hbox_ne.image _
        have h_im_nn : ∀ v ∈
            ((fun s' : Fin M_grid → ℝ =>
              Real.exp ((l'.map (fun k => rGrid k * |s' k|)).sum) *
                f ((y + t • w) + (l'.map s').sum • w)) '' boxOf a l'), 0 ≤ v := by
          rintro _ ⟨s', _, rfl⟩
          exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)
        rw [← real_sInf_mul_pos (Real.exp_pos _) h_im_ne h_im_nn]
        congr 1
        ext v
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨s', hs', rfl⟩, rfl⟩
          refine ⟨s', hs', ?_⟩
          rw [← mul_assoc, ← Real.exp_add, add_assoc y, ← add_smul]
        · rintro ⟨s', hs', rfl⟩
          refine ⟨_, ⟨s', hs', rfl⟩, ?_⟩
          rw [← mul_assoc, ← Real.exp_add, add_assoc y, ← add_smul]
      have houter_img :
          (fun t : ℝ =>
            Real.exp (rGrid j * |t|) *
              (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) (y + t • w)) ''
            Set.Icc (-a j) (a j) =
          (fun t : ℝ =>
            sInf ((fun s' : Fin M_grid → ℝ =>
              Real.exp (rGrid j * |t| + (l'.map (fun k => rGrid k * |s' k|)).sum) *
                f (y + (t + (l'.map s').sum) • w)) '' boxOf a l')) ''
            Set.Icc (-a j) (a j) := by
        ext v
        simp only [Set.mem_image]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hinner t).symm⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hinner t⟩
      have himg_eq :
          (fun p : ℝ × (Fin M_grid → ℝ) =>
            Real.exp (rGrid j * |p.1| + (l'.map (fun k => rGrid k * |p.2 k|)).sum) *
              f (y + (p.1 + (l'.map p.2).sum) • w)) ''
            (Set.Icc (-a j) (a j) ×ˢ boxOf a l') =
          (fun s : Fin M_grid → ℝ =>
            Real.exp (((j :: l').map (fun k => rGrid k * |s k|)).sum) *
              f (y + ((j :: l').map s).sum • w)) '' boxOf a (j :: l') := by
        ext v
        simp only [Set.mem_image, Set.mem_prod, Prod.exists]
        constructor
        · rintro ⟨t, s', ⟨ht, hs'⟩, rfl⟩
          refine ⟨Function.update s' j t, ?_, ?_⟩
          · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
            · rcases List.mem_cons.mp hk with rfl | hk'
              · rw [Function.update_self]
                exact abs_le.mpr ht
              · have hne : k ≠ j := fun heq => hj_not (heq ▸ hk')
                rw [Function.update_of_ne hne]
                exact hs'.1 k hk'
            · have hne : k ≠ j := fun heq => hk (heq ▸ List.mem_cons.mpr (Or.inl rfl))
              have hk' : k ∉ l' := fun hmem => hk (List.mem_cons.mpr (Or.inr hmem))
              rw [Function.update_of_ne hne]
              exact hs'.2 k hk'
          · have hmap1 : l'.map (fun k => rGrid k * |Function.update s' j t k|) =
                l'.map (fun k => rGrid k * |s' k|) :=
              list_map_congr l' fun k hk => by
                have hne : k ≠ j := fun heq => hj_not (heq ▸ hk)
                rw [Function.update_of_ne hne]
            have hmap2 : l'.map (Function.update s' j t) = l'.map s' :=
              list_map_congr l' fun k hk => by
                have hne : k ≠ j := fun heq => hj_not (heq ▸ hk)
                rw [Function.update_of_ne hne]
            simp only [List.map_cons, List.sum_cons, Function.update_self, hmap1, hmap2]
        · rintro ⟨s, hs, rfl⟩
          refine ⟨s j, Function.update s j 0,
              ⟨abs_le.mp (hs.1 j (List.mem_cons.mpr (Or.inl rfl))), ?_⟩, ?_⟩
          · refine ⟨fun k hk => ?_, fun k hk => ?_⟩
            · have hne : k ≠ j := fun heq => hj_not (heq ▸ hk)
              rw [Function.update_of_ne hne]
              exact hs.1 k (List.mem_cons.mpr (Or.inr hk))
            · by_cases hkj : k = j
              · subst hkj
                exact Function.update_self k 0 s
              · rw [Function.update_of_ne hkj]
                exact hs.2 k (fun hmem => by
                  rcases List.mem_cons.mp hmem with rfl | hk'
                  · exact hkj rfl
                  · exact hk hk')
          · have hmap1 : l'.map (fun k => rGrid k * |Function.update s j 0 k|) =
                l'.map (fun k => rGrid k * |s k|) :=
              list_map_congr l' fun k hk => by
                have hne : k ≠ j := fun heq => hj_not (heq ▸ hk)
                rw [Function.update_of_ne hne]
            have hmap2 : l'.map (Function.update s j 0) = l'.map s :=
              list_map_congr l' fun k hk => by
                have hne : k ≠ j := fun heq => hj_not (heq ▸ hk)
                rw [Function.update_of_ne hne]
            simp only [List.map_cons, List.sum_cons, hmap1, hmap2]
      have hA : (Set.Icc (-a j) (a j)).Nonempty := Set.nonempty_Icc.mpr (by linarith [ha j])
      have hB : (boxOf a l').Nonempty := ⟨0, zero_mem_boxOf ha l'⟩
      change sInf ((fun t : ℝ => Real.exp (rGrid j * |t|) *
          (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) (y + t • w)) ''
          Set.Icc (-a j) (a j)) = _
      rw [houter_img,
        sInf_image_sInf hA hB (fun _ _ _ _ => mul_nonneg (Real.exp_nonneg _) (hf_nn _)),
        himg_eq]

set_option linter.unusedVariables false in
lemma weightedErode_eq_sInf_box {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    weightedErode P w u f y =
      Real.exp (-u) *
        sInf ((fun s : Fin M_grid → ℝ =>
          Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
            f (y + (∑ j : Fin M_grid, s j) • w)) '' erodeBox P u) := by
  unfold weightedErode erodeProfile
  have hfold := foldr_erode_eq_sInf_box w (fun j => aFun_nonneg P j u)
    (List.finRange M_grid) (List.nodup_finRange M_grid) hf_nn y
  have hbox : boxOf (fun j => P.aFun j u) (List.finRange M_grid) = erodeBox P u := by
    ext s
    simp only [boxOf, erodeBox, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h1, _⟩ j
      exact h1 j (List.mem_finRange j)
    · intro hs
      exact ⟨fun j _ => hs j, fun j hj => absurd (List.mem_finRange j) hj⟩
  have hfun :
      (fun s : Fin M_grid → ℝ =>
        Real.exp (((List.finRange M_grid).map (fun j => rGrid j * |s j|)).sum) *
          f (y + ((List.finRange M_grid).map s).sum • w)) =
      fun s : Fin M_grid → ℝ =>
        Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
          f (y + (∑ j : Fin M_grid, s j) • w) := by
    ext s
    rw [← Fin.sum_univ_def (fun j => rGrid j * |s j|), ← Fin.sum_univ_def s]
  change Real.exp (-u) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) (P.aFun j u) w g) f y) = _
  rw [hfold, hbox, hfun]

lemma weightedErode_le_box_term {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ)
    {s : Fin M_grid → ℝ} (hs : s ∈ erodeBox P u) :
    weightedErode P w u f y ≤
      Real.exp (-u) * Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
        f (y + (∑ j : Fin M_grid, s j) • w) := by
  rw [weightedErode_eq_sInf_box P w u hf_cont hf_nn y, mul_assoc]
  have hbdd : BddBelow
      ((fun t : Fin M_grid → ℝ =>
        Real.exp (∑ j : Fin M_grid, rGrid j * |t j|) *
          f (y + (∑ j : Fin M_grid, t j) • w)) '' erodeBox P u) :=
    ⟨0, by rintro _ ⟨t, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
  exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨s, hs, rfl⟩) (Real.exp_nonneg (-u))

lemma weightedErode_exists_box_mem {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    ∃ s ∈ erodeBox P u,
      weightedErode P w u f y =
        Real.exp (-u) * Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) *
          f (y + (∑ j : Fin M_grid, s j) • w) := by
  let g : (Fin M_grid → ℝ) → ℝ := fun s =>
    Real.exp (∑ j : Fin M_grid, rGrid j * |s j|) * f (y + (∑ j : Fin M_grid, s j) • w)
  have h_exp_arg : Continuous (fun s : Fin M_grid → ℝ => ∑ j : Fin M_grid, rGrid j * |s j|) :=
    continuous_sum_univ fun j => continuous_const.mul (continuous_abs.comp (continuous_apply j))
  have h_shift : Continuous (fun s : Fin M_grid → ℝ => ∑ j : Fin M_grid, s j) :=
    continuous_sum_univ fun j => continuous_apply j
  have hg : Continuous g :=
    (Real.continuous_exp.comp h_exp_arg).mul
      (hf_cont.comp (continuous_const.add (h_shift.smul continuous_const)))
  obtain ⟨s₀, hs₀, hmin⟩ :=
    (erodeBox_isCompact P u).exists_isMinOn (erodeBox_nonempty P u) hg.continuousOn
  have hmin' : ∀ s ∈ erodeBox P u, g s₀ ≤ g s := Filter.eventually_principal.mp hmin
  have hsInf : sInf (g '' erodeBox P u) = g s₀ := le_antisymm
    (csInf_le ⟨g s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs⟩ ⟨s₀, hs₀, rfl⟩)
    (le_csInf ((erodeBox_nonempty P u).image g) (by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs))
  refine ⟨s₀, hs₀, ?_⟩
  rw [weightedErode_eq_sInf_box P w u hf_cont hf_nn y, hsInf, mul_assoc]

private lemma clamp_box_dist (P : ProfileData) (u v : ℝ) {s : Fin M_grid → ℝ}
    (hs : s ∈ erodeBox P u) :
    let s' : Fin M_grid → ℝ := fun j => max (-P.aFun j v) (min (P.aFun j v) (s j))
    s' ∈ erodeBox P v ∧ ∀ j, |s' j - s j| ≤ |P.aFun j u - P.aFun j v| := by
  intro s'
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hb : 0 ≤ P.aFun j v := aFun_nonneg P j v
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hb : 0 ≤ P.aFun j v := aFun_nonneg P j v
    have hsu := abs_le.mp (hs j)
    dsimp only [s']
    by_cases h1 : s j < -P.aFun j v
    · have hmin : min (P.aFun j v) (s j) = s j := min_eq_right (by linarith)
      have hmax : max (-P.aFun j v) (s j) = -P.aFun j v := max_eq_left h1.le
      rw [hmin, hmax, abs_of_nonneg (by linarith)]
      have hdiff : -P.aFun j v - s j ≤ P.aFun j u - P.aFun j v := by linarith [hsu.1]
      exact le_trans hdiff (le_abs_self _)
    · by_cases h2 : P.aFun j v < s j
      · have hmin : min (P.aFun j v) (s j) = P.aFun j v := min_eq_left h2.le
        have hmax : max (-P.aFun j v) (P.aFun j v) = P.aFun j v := max_eq_right (by linarith)
        rw [hmin, hmax, abs_of_nonpos (by linarith)]
        have hdiff : -(P.aFun j v - s j) ≤ P.aFun j u - P.aFun j v := by linarith [hsu.2]
        exact le_trans hdiff (le_abs_self _)
      · have hge : -P.aFun j v ≤ s j := not_lt.mp h1
        have hle : s j ≤ P.aFun j v := not_lt.mp h2
        rw [min_eq_right hle, max_eq_right hge, sub_self, abs_zero]
        exact abs_nonneg _

lemma weightedErode_tendstoUniformly {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (u₀ : ℝ) :
    TendstoUniformly (fun u y => weightedErode P w u f y) (weightedErode P w u₀ f) (nhds u₀) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨M_f, hM_f_pos, hM_f⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z, |f z| ≤ M := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ :=
        hf.hasCompactSupport.isCompact.exists_isMaxOn hne hf.continuous.abs.continuousOn
      have hz₀' : ∀ z ∈ tsupport f, |f z| ≤ |f z₀| := Filter.eventually_principal.mp hz₀
      refine ⟨|f z₀| + 1, by positivity, fun z => ?_⟩
      by_cases hz : z ∈ tsupport f
      · linarith [hz₀' z hz]
      · have hfz : f z = 0 := Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
        rw [hfz, abs_zero]
        positivity
    · refine ⟨1, zero_lt_one, fun z => ?_⟩
      have hz : z ∉ tsupport f := fun hmem => hne ⟨z, hmem⟩
      have hfz : f z = 0 := Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
      rw [hfz, abs_zero]
      exact zero_le_one
  let A : ℝ := ∑ j : Fin M_grid, rGrid j * P.aFun j (u₀ + 1)
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun j _ => mul_nonneg (rGrid_pos j).le (aFun_nonneg P j (u₀ + 1))
  let K_exp : Set ℝ := Set.Icc (-(u₀ + 1)) (-(u₀ - 1) + A)
  have hK_exp : IsCompact K_exp := isCompact_Icc
  let E_max : ℝ := Real.exp (-(u₀ - 1) + A)
  have hE_max_pos : 0 < E_max := Real.exp_pos _
  have huc_f : UniformContinuous f :=
    hf.hasCompactSupport.uniformContinuous_of_continuous hf.continuous
  obtain ⟨δ_f, hδ_f, hδ_f_spec⟩ :=
    Metric.uniformContinuous_iff.mp huc_f (ε / (4 * E_max)) (by positivity)
  have huc_exp : UniformContinuousOn Real.exp K_exp :=
    hK_exp.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  obtain ⟨δ_e, hδ_e, hδ_e_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp huc_exp (ε / (4 * M_f)) (by positivity)
  let g₁ : ℝ → ℝ := fun u => |u - u₀| + ∑ j : Fin M_grid, rGrid j * |P.aFun j u - P.aFun j u₀|
  let g₂ : ℝ → ℝ := fun u => (∑ j : Fin M_grid, |P.aFun j u - P.aFun j u₀|) * ‖w‖
  have hg₁_cont : Continuous g₁ :=
    (continuous_abs.comp (continuous_id.sub continuous_const)).add
      (continuous_sum_univ fun j =>
        continuous_const.mul (continuous_abs.comp ((aFun_continuous P j).sub continuous_const)))
  have hg₂_cont : Continuous g₂ :=
    (continuous_sum_univ fun j =>
      continuous_abs.comp ((aFun_continuous P j).sub continuous_const)).mul continuous_const
  have hg₁_zero : g₁ u₀ = 0 := by simp [g₁]
  have hg₂_zero : g₂ u₀ = 0 := by simp [g₂]
  have hg₁_nn : ∀ u, 0 ≤ g₁ u := fun u =>
    add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (rGrid_pos j).le (abs_nonneg _))
  have hg₂_nn : ∀ u, 0 ≤ g₂ u := fun u =>
    mul_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _) (norm_nonneg w)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.continuous_iff.mp hg₁_cont u₀ δ_e hδ_e
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuous_iff.mp hg₂_cont u₀ δ_f hδ_f
  let δ : ℝ := min 1 (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, ?_⟩
  intro u hu_dist y
  have hu_lt1 : |u - u₀| < 1 := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le hu_dist (min_le_left _ _)
  have hu_Icc : u ∈ Set.Icc (u₀ - 1) (u₀ + 1) := by
    rcases abs_lt.mp hu_lt1 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hu₀_Icc : u₀ ∈ Set.Icc (u₀ - 1) (u₀ + 1) := ⟨by linarith, by linarith⟩
  have hg₁_lt : g₁ u < δ_e := by
    have h := hδ₁_spec u (lt_of_lt_of_le hu_dist (le_trans (min_le_right _ _) (min_le_left _ _)))
    rwa [hg₁_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hg₁_nn u)] at h
  have hg₂_lt : g₂ u < δ_f := by
    have h := hδ₂_spec u (lt_of_lt_of_le hu_dist (le_trans (min_le_right _ _) (min_le_right _ _)))
    rwa [hg₂_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hg₂_nn u)] at h
  have h_diff_bound : ∀ {u₁ u₂ : ℝ} {s₁ s₂ : Fin M_grid → ℝ},
      u₁ ∈ Set.Icc (u₀ - 1) (u₀ + 1) → u₂ ∈ Set.Icc (u₀ - 1) (u₀ + 1) →
      s₁ ∈ erodeBox P u₁ → s₂ ∈ erodeBox P u₂ →
      |u₁ - u₂| ≤ |u - u₀| →
      (∀ j, |s₁ j - s₂ j| ≤ |P.aFun j u - P.aFun j u₀|) →
      |Real.exp (-u₁) * Real.exp (∑ j : Fin M_grid, rGrid j * |s₁ j|) *
          f (y + (∑ j : Fin M_grid, s₁ j) • w) -
        Real.exp (-u₂) * Real.exp (∑ j : Fin M_grid, rGrid j * |s₂ j|) *
          f (y + (∑ j : Fin M_grid, s₂ j) • w)| < ε / 2 := by
    intro u₁ u₂ s₁ s₂ hu₁ hu₂ hs₁ hs₂ hu_diff hs_diff
    let α₁ : ℝ := -u₁ + ∑ j : Fin M_grid, rGrid j * |s₁ j|
    let α₂ : ℝ := -u₂ + ∑ j : Fin M_grid, rGrid j * |s₂ j|
    have hα₁ : α₁ ∈ K_exp := by
      have hsum_nn : 0 ≤ ∑ j : Fin M_grid, rGrid j * |s₁ j| :=
        Finset.sum_nonneg fun j _ => mul_nonneg (rGrid_pos j).le (abs_nonneg _)
      have hsum_le : ∑ j : Fin M_grid, rGrid j * |s₁ j| ≤ A :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_trans (hs₁ j) (aFun_monotone P j hu₁.2)) (rGrid_pos j).le
      exact ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩
    have hα₂ : α₂ ∈ K_exp := by
      have hsum_nn : 0 ≤ ∑ j : Fin M_grid, rGrid j * |s₂ j| :=
        Finset.sum_nonneg fun j _ => mul_nonneg (rGrid_pos j).le (abs_nonneg _)
      have hsum_le : ∑ j : Fin M_grid, rGrid j * |s₂ j| ≤ A :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (le_trans (hs₂ j) (aFun_monotone P j hu₂.2)) (rGrid_pos j).le
      exact ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
    have hα_dist : dist α₁ α₂ < δ_e := by
      have hα_eq : α₁ - α₂ = (u₂ - u₁) + ∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|) := by
        dsimp only [α₁, α₂]
        have hsub : (∑ j : Fin M_grid, rGrid j * |s₁ j|) -
            (∑ j : Fin M_grid, rGrid j * |s₂ j|) =
            ∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hsum_abs : |∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|)| ≤
          ∑ j : Fin M_grid, rGrid j * |P.aFun j u - P.aFun j u₀| := by
        calc
          |∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|)|
            ≤ ∑ j : Fin M_grid, |rGrid j * (|s₁ j| - |s₂ j|)| := abs_sum_univ_le _
          _ = ∑ j : Fin M_grid, rGrid j * |(|s₁ j| - |s₂ j|)| := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_of_nonneg (rGrid_pos j).le]
          _ ≤ ∑ j : Fin M_grid, rGrid j * |P.aFun j u - P.aFun j u₀| := by
                refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (rGrid_pos j).le
                exact le_trans (abs_abs_sub_abs_le (s₁ j) (s₂ j)) (hs_diff j)
      have h_le : |α₁ - α₂| ≤ g₁ u := by
        rw [hα_eq]
        calc
          |(u₂ - u₁) + ∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|)|
            ≤ |u₂ - u₁| + |∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|)| := abs_add_le _ _
          _ = |u₁ - u₂| + |∑ j : Fin M_grid, rGrid j * (|s₁ j| - |s₂ j|)| := by
                rw [abs_sub_comm]
          _ ≤ |u - u₀| + ∑ j : Fin M_grid, rGrid j * |P.aFun j u - P.aFun j u₀| :=
                add_le_add hu_diff hsum_abs
      rw [Real.dist_eq]
      exact lt_of_le_of_lt h_le hg₁_lt
    let z₁ : Fin d → ℝ := y + (∑ j : Fin M_grid, s₁ j) • w
    let z₂ : Fin d → ℝ := y + (∑ j : Fin M_grid, s₂ j) • w
    have hz_dist : dist z₁ z₂ < δ_f := by
      have hz_eq : z₁ - z₂ = (∑ j : Fin M_grid, (s₁ j - s₂ j)) • w := by
        dsimp only [z₁, z₂]
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_sub_distrib]
        ring
      have hz_le : dist z₁ z₂ ≤ g₂ u := by
        rw [dist_eq_norm, hz_eq, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
        calc
          |∑ j : Fin M_grid, (s₁ j - s₂ j)|
            ≤ ∑ j : Fin M_grid, |s₁ j - s₂ j| := abs_sum_univ_le _
          _ ≤ ∑ j : Fin M_grid, |P.aFun j u - P.aFun j u₀| :=
              Finset.sum_le_sum fun j _ => hs_diff j
      exact lt_of_le_of_lt hz_le hg₂_lt
    have hexp_diff : |Real.exp α₁ - Real.exp α₂| < ε / (4 * M_f) := by
      have h := hδ_e_spec α₁ hα₁ α₂ hα₂ hα_dist
      rwa [Real.dist_eq] at h
    have hf_diff : |f z₁ - f z₂| < ε / (4 * E_max) := by
      have h := hδ_f_spec hz_dist
      rwa [Real.dist_eq] at h
    have hexp_le : Real.exp α₂ ≤ E_max := Real.exp_le_exp.mpr hα₂.2
    have hcomb1 : Real.exp (-u₁) * Real.exp (∑ j : Fin M_grid, rGrid j * |s₁ j|) = Real.exp α₁ :=
      (Real.exp_add (-u₁) _).symm
    have hcomb2 : Real.exp (-u₂) * Real.exp (∑ j : Fin M_grid, rGrid j * |s₂ j|) = Real.exp α₂ :=
      (Real.exp_add (-u₂) _).symm
    rw [hcomb1, hcomb2]
    change |Real.exp α₁ * f z₁ - Real.exp α₂ * f z₂| < ε / 2
    have htri : |Real.exp α₁ * f z₁ - Real.exp α₂ * f z₂| ≤
        |Real.exp α₁ - Real.exp α₂| * |f z₁| + Real.exp α₂ * |f z₁ - f z₂| := by
      have heq : Real.exp α₁ * f z₁ - Real.exp α₂ * f z₂ =
          (Real.exp α₁ - Real.exp α₂) * f z₁ + Real.exp α₂ * (f z₁ - f z₂) := by ring
      rw [heq]
      calc
        |(Real.exp α₁ - Real.exp α₂) * f z₁ + Real.exp α₂ * (f z₁ - f z₂)|
          ≤ |(Real.exp α₁ - Real.exp α₂) * f z₁| + |Real.exp α₂ * (f z₁ - f z₂)| :=
            abs_add_le _ _
        _ = |Real.exp α₁ - Real.exp α₂| * |f z₁| + Real.exp α₂ * |f z₁ - f z₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hterm1 : |Real.exp α₁ - Real.exp α₂| * |f z₁| < ε / 4 := by
      calc
        |Real.exp α₁ - Real.exp α₂| * |f z₁|
          ≤ |Real.exp α₁ - Real.exp α₂| * M_f := mul_le_mul_of_nonneg_left (hM_f _) (abs_nonneg _)
        _ < (ε / (4 * M_f)) * M_f := mul_lt_mul_of_pos_right hexp_diff hM_f_pos
        _ = ε / 4 := by rw [← div_div, div_mul_cancel₀ _ hM_f_pos.ne']
    have hterm2 : Real.exp α₂ * |f z₁ - f z₂| < ε / 4 := by
      calc
        Real.exp α₂ * |f z₁ - f z₂|
          < Real.exp α₂ * (ε / (4 * E_max)) := mul_lt_mul_of_pos_left hf_diff (Real.exp_pos _)
        _ ≤ E_max * (ε / (4 * E_max)) := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = ε / 4 := by rw [mul_comm E_max, ← div_div, div_mul_cancel₀ _ hE_max_pos.ne']
    linarith
  have h_upper : weightedErode P w u f y - weightedErode P w u₀ f y < ε / 2 := by
    obtain ⟨s₀, hs₀, heq₀⟩ :=
      weightedErode_exists_box_mem P w u₀ hf.continuous (admissible_nonneg hf) y
    let s₁ : Fin M_grid → ℝ := fun j => max (-P.aFun j u) (min (P.aFun j u) (s₀ j))
    obtain ⟨hs₁, hs₁_dist⟩ := clamp_box_dist P u₀ u hs₀
    change s₁ ∈ erodeBox P u at hs₁
    change ∀ j, |s₁ j - s₀ j| ≤ |P.aFun j u₀ - P.aFun j u| at hs₁_dist
    have hle := weightedErode_le_box_term P w u hf.continuous (admissible_nonneg hf) y hs₁
    have hs₁_dist' : ∀ j, |s₁ j - s₀ j| ≤ |P.aFun j u - P.aFun j u₀| := fun j => by
      rw [abs_sub_comm (P.aFun j u)]
      exact hs₁_dist j
    have hdiff := h_diff_bound hu_Icc hu₀_Icc hs₁ hs₀ le_rfl hs₁_dist'
    have hdiff' := (abs_lt.mp hdiff).2
    linarith
  have h_lower : weightedErode P w u₀ f y - weightedErode P w u f y < ε / 2 := by
    obtain ⟨s₂, hs₂, heq₂⟩ :=
      weightedErode_exists_box_mem P w u hf.continuous (admissible_nonneg hf) y
    let s₃ : Fin M_grid → ℝ := fun j => max (-P.aFun j u₀) (min (P.aFun j u₀) (s₂ j))
    obtain ⟨hs₃, hs₃_dist⟩ := clamp_box_dist P u u₀ hs₂
    change s₃ ∈ erodeBox P u₀ at hs₃
    change ∀ j, |s₃ j - s₂ j| ≤ |P.aFun j u - P.aFun j u₀| at hs₃_dist
    have hle := weightedErode_le_box_term P w u₀ hf.continuous (admissible_nonneg hf) y hs₃
    have hdiff := h_diff_bound hu₀_Icc hu_Icc hs₃ hs₂ (abs_sub_comm u₀ u).le hs₃_dist
    have hdiff' := (abs_lt.mp hdiff).2
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma erode_comm_foldr {d : ℕ} (w : Fin d → ℝ) {r c : ℝ} (hc : 0 ≤ c)
    {a : Fin M_grid → ℝ} (ha : ∀ j, 0 ≤ a j) (l : List (Fin M_grid))
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    erode r c w (l.foldr (fun j g => erode (rGrid j) (a j) w g) f) y =
      l.foldr (fun j g => erode (rGrid j) (a j) w g) (erode r c w f) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldr_cons]
      have hcont_l : Continuous (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) :=
        continuous_foldr_erode w ha l' hf_cont
      have hnn_l : ∀ z, 0 ≤ l'.foldr (fun k g => erode (rGrid k) (a k) w g) f z :=
        nonneg_foldr_erode w a l' hf_nn
      calc
        erode r c w (erode (rGrid j) (a j) w (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f)) y
          = erode (rGrid j) (a j) w
              (erode r c w (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f)) y :=
            erode_comm hc (ha j) w hcont_l hnn_l y
        _ = erode (rGrid j) (a j) w
              (l'.foldr (fun k g => erode (rGrid k) (a k) w g) (erode r c w f)) y := by
            congr 1
            ext z
            exact ih z

private lemma foldr_erode_add {d : ℕ} (w : Fin d → ℝ) {a b : Fin M_grid → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (l : List (Fin M_grid))
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    l.foldr (fun j g => erode (rGrid j) (a j + b j) w g) f y =
      l.foldr (fun j g => erode (rGrid j) (b j) w g)
        (l.foldr (fun j g => erode (rGrid j) (a j) w g) f) y := by
  induction l generalizing y with
  | nil => rfl
  | cons j l' ih =>
      simp only [List.foldr_cons]
      have hcont_a : Continuous (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) :=
        continuous_foldr_erode w ha l' hf_cont
      have hnn_a : ∀ z, 0 ≤ l'.foldr (fun k g => erode (rGrid k) (a k) w g) f z :=
        nonneg_foldr_erode w a l' hf_nn
      have heq_l : l'.foldr (fun k g => erode (rGrid k) (a k + b k) w g) f =
          l'.foldr (fun k g => erode (rGrid k) (b k) w g)
            (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f) :=
        funext ih
      calc
        erode (rGrid j) (a j + b j) w
            (l'.foldr (fun k g => erode (rGrid k) (a k + b k) w g) f) y
          = erode (rGrid j) (a j + b j) w
              (l'.foldr (fun k g => erode (rGrid k) (b k) w g)
                (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f)) y := by
            rw [heq_l]
        _ = erode (rGrid j) (b j) w
              (erode (rGrid j) (a j) w
                (l'.foldr (fun k g => erode (rGrid k) (b k) w g)
                  (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f))) y := by
            rw [add_comm (a j) (b j)]
            exact (erode_add (rGrid_pos j).le (hb j) (ha j) w
              (continuous_foldr_erode w hb l' hcont_a)
              (nonneg_foldr_erode w b l' hnn_a) y).symm
        _ = erode (rGrid j) (b j) w
              (l'.foldr (fun k g => erode (rGrid k) (b k) w g)
                (erode (rGrid j) (a j) w
                  (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f))) y := by
            have hcomm :
                erode (rGrid j) (a j) w
                  (l'.foldr (fun k g => erode (rGrid k) (b k) w g)
                    (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f)) =
                l'.foldr (fun k g => erode (rGrid k) (b k) w g)
                  (erode (rGrid j) (a j) w
                    (l'.foldr (fun k g => erode (rGrid k) (a k) w g) f)) :=
              funext (erode_comm_foldr w (r := rGrid j) (ha j) hb l' hcont_a hnn_a)
            rw [hcomm]

lemma weightedErode_semigroup {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (i : Fin N_grid)
    {u v : ℝ} (hu : uGrid i.castSucc ≤ u) (huv : u ≤ v) (hv : v ≤ uGrid i.succ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    weightedErode P w v f y =
      Real.exp (-(v - u)) *
        ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) ((v - u) * P.cVal i j) w g)
          (weightedErode P w u f)) y := by
  have ha_u : ∀ j, 0 ≤ P.aFun j u := fun j => aFun_nonneg P j u
  have hb : ∀ j, 0 ≤ (v - u) * P.cVal i j := fun j =>
    mul_nonneg (sub_nonneg.mpr huv) (cVal_nonneg P i j)
  have ha_eq : ∀ j, P.aFun j v = P.aFun j u + (v - u) * P.cVal i j := by
    intro j
    rw [aFun_on_interval P i j ⟨hu, le_trans huv hv⟩,
      aFun_on_interval P i j ⟨le_trans hu huv, hv⟩]
    ring
  have hfold_eq :
      erodeProfile P w v f y =
        (List.finRange M_grid).foldr
          (fun j g => erode (rGrid j) (P.aFun j u + (v - u) * P.cVal i j) w g) f y := by
    unfold erodeProfile erodeStep
    rw [foldr_erode_congr w ha_eq (List.finRange M_grid) f]
  have hadd := foldr_erode_add w ha_u hb (List.finRange M_grid)
    hf.continuous (admissible_nonneg hf) y
  have hsmul := foldr_erode_smul w (fun j => (v - u) * P.cVal i j) (List.finRange M_grid)
    (Real.exp_nonneg (-u)) (erodeProfile P w u f)
  unfold weightedErode
  rw [hfold_eq, hadd]
  change Real.exp (-v) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) ((v - u) * P.cVal i j) w g)
        (erodeProfile P w u f) y) =
    Real.exp (-(v - u)) *
      ((List.finRange M_grid).foldr (fun j g => erode (rGrid j) ((v - u) * P.cVal i j) w g)
        (fun z => Real.exp (-u) * erodeProfile P w u f z) y)
  rw [hsmul]
  have hexp : Real.exp (-v) = Real.exp (-(v - u)) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp, mul_assoc]

lemma erosionMass_continuous {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Continuous (erosionMass P w f) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  have hf_supp : ∀ y ∉ tsupport f, f y = 0 := fun y hy =>
    Function.notMem_support.mp fun hs => hy (subset_tsupport f hs)
  exact mass_tendsto_of_tendstoUniformly hf.hasCompactSupport.isCompact
    (fun u => (admissible_weightedErode P w u hf).continuous)
    (admissible_weightedErode P w u₀ hf).continuous
    (fun u => weightedErode_eq_zero_of_compl P w u (admissible_nonneg hf) hf_supp)
    (weightedErode_eq_zero_of_compl P w u₀ (admissible_nonneg hf) hf_supp)
    (weightedErode_tendstoUniformly P w hf u₀)

lemma erosionDerivRhs_continuous {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (i : Fin N_grid)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Continuous (erosionDerivRhs P w i f) := by
  have hf_supp : ∀ y ∉ tsupport f, f y = 0 := fun y hy =>
    Function.notMem_support.mp fun hs => hy (subset_tsupport f hs)
  have hsymm_cont : ∀ j : Fin M_grid,
      Continuous (fun u => P.cVal i j * symmVar (rGrid j) w (weightedErode P w u f)) := by
    intro j
    rw [continuous_iff_continuousAt]
    intro u₀
    have hvar : Filter.Tendsto (fun u => symmVar (rGrid j) w (weightedErode P w u f))
        (nhds u₀) (nhds (symmVar (rGrid j) w (weightedErode P w u₀ f))) :=
      symmVar_tendsto_of_tendstoUniformly (rGrid j) w hf.hasCompactSupport.isCompact
        (fun u => admissible_weightedErode P w u hf)
        (fun u => weightedErode_eq_zero_of_compl P w u (admissible_nonneg hf) hf_supp)
        (weightedErode_tendstoUniformly P w hf u₀)
    exact tendsto_const_nhds.mul hvar
  exact ((erosionMass_continuous P w hf).add (continuous_sum_univ hsymm_cont)).neg

private lemma erode_tendstoUniformly_seq {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (w : Fin d → ℝ)
    {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ} {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0))
    (hg_adm : ∀ k, Admissible (g k)) (hf_adm : Admissible f)
    (hunif : TendstoUniformly g f Filter.atTop) :
    TendstoUniformly (fun k y => erode r (a k) w (g k) y) f Filter.atTop := by
  let g' : ℕ → (Fin d → ℝ) → ℝ := fun k => erodePlus r (a k) w (g k)
  have hg' : ∀ k, Admissible (g' k) := fun k => admissible_erodePlus (ha_nn k) w (hg_adm k)
  have hunif' : TendstoUniformly g' f Filter.atTop :=
    erodePlus_tendstoUniformly hr w ha_nn ha_lim hg_adm hf_adm hunif
  have hunif'' : TendstoUniformly (fun k y => erodePlus r (a k) (-w) (g' k) y) f Filter.atTop :=
    erodePlus_tendstoUniformly hr (-w) ha_nn ha_lim hg' hf_adm hunif'
  have heq :
      (fun k y => erodePlus r (a k) (-w) (g' k) y) = (fun k y => erode r (a k) w (g k) y) := by
    ext k y
    exact (erode_eq_erodePlus_comp hr (ha_nn k) w (hg_adm k).continuous
      (admissible_nonneg (hg_adm k)) y).symm
  rwa [← heq]

private lemma foldr_erode_mass_deriv_seq {d : ℕ} (w : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, Admissible (g k)) (hsupp : ∀ k, ∀ y ∉ K, g k y = 0)
    (hunif : TendstoUniformly g f Filter.atTop)
    {c : Fin M_grid → ℝ} (hc : ∀ j, 0 ≤ c j) {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_lim : Filter.Tendsto t Filter.atTop (nhds 0)) :
    ∀ l : List (Fin M_grid),
      let F : ℕ → (Fin d → ℝ) → ℝ :=
        fun k => l.foldr (fun j h => erode (rGrid j) (t k * c j) w h) (g k)
      (∀ k, Admissible (F k)) ∧
      (∀ k, ∀ y ∉ K, F k y = 0) ∧
      TendstoUniformly F f Filter.atTop ∧
      Filter.Tendsto (fun k => (mass (g k) - mass (F k)) / t k) Filter.atTop
        (nhds (l.map (fun j => c j * symmVar (rGrid j) w f)).sum) := by
  obtain ⟨hf_adm, _⟩ := admissible_of_tendstoUniformly hK hg hsupp hunif
  intro l
  induction l with
  | nil =>
      refine ⟨hg, hsupp, hunif, ?_⟩
      simp only [List.foldr_nil, List.map_nil, List.sum_nil, sub_self, zero_div]
      exact tendsto_const_nhds
  | cons j l' ih =>
      rcases ih with ⟨hF'_adm, hF'_supp, hF'_unif, hF'_deriv⟩
      let F' : ℕ → (Fin d → ℝ) → ℝ :=
        fun k => l'.foldr (fun m h => erode (rGrid m) (t k * c m) w h) (g k)
      let F : ℕ → (Fin d → ℝ) → ℝ :=
        fun k => erode (rGrid j) (t k * c j) w (F' k)
      have ha_nn : ∀ k, 0 ≤ t k * c j := fun k => mul_nonneg (ht_pos k).le (hc j)
      have ha_lim : Filter.Tendsto (fun k => t k * c j) Filter.atTop (nhds 0) := by
        simpa only [zero_mul] using ht_lim.mul (tendsto_const_nhds (x := c j))
      have hF_adm : ∀ k, Admissible (F k) := fun k =>
        admissible_erode (ha_nn k) w (hF'_adm k)
      have hF_supp : ∀ k, ∀ y ∉ K, F k y = 0 := fun k y hy =>
        erode_eq_zero_of_compl (ha_nn k) w (admissible_nonneg (hF'_adm k)) (hF'_supp k) hy
      have hF_unif : TendstoUniformly F f Filter.atTop :=
        erode_tendstoUniformly_seq (rGrid_pos j).le w ha_nn ha_lim hF'_adm hf_adm hF'_unif
      have hstep : Filter.Tendsto (fun k => (mass (F' k) - mass (F k)) / t k) Filter.atTop
          (nhds (c j * symmVar (rGrid j) w f)) := by
        rcases (hc j).eq_or_lt with hcj0 | hcj_pos
        · have hzero : ∀ k, (mass (F' k) - mass (F k)) / t k = 0 := fun k => by
            dsimp only [F]
            rw [← hcj0, mul_zero, erode_zero_radius, sub_self, zero_div]
          simp only [hzero, ← hcj0, zero_mul]
          exact tendsto_const_nhds
        · have ha_pos : ∀ k, 0 < t k * c j := fun k => mul_pos (ht_pos k) hcj_pos
          have hderiv := erode_mass_deriv_seq (rGrid_pos j) w hK hF'_adm hF'_supp hF'_unif
            ha_pos ha_lim
          have hmul := (tendsto_const_nhds (x := c j)).mul hderiv
          refine hmul.congr fun k => ?_
          dsimp only [F]
          have hcj_ne : c j ≠ 0 := hcj_pos.ne'
          calc
            c j * ((mass (F' k) - mass (erode (rGrid j) (t k * c j) w (F' k))) / (t k * c j))
              = (c j / c j) *
                  ((mass (F' k) - mass (erode (rGrid j) (t k * c j) w (F' k))) / t k) := by ring
            _ = 1 * ((mass (F' k) - mass (erode (rGrid j) (t k * c j) w (F' k))) / t k) := by
                  rw [div_self hcj_ne]
            _ = (mass (F' k) - mass (erode (rGrid j) (t k * c j) w (F' k))) / t k := one_mul _
      have hsum : Filter.Tendsto
          (fun k => (mass (F' k) - mass (F k)) / t k + (mass (g k) - mass (F' k)) / t k)
          Filter.atTop
          (nhds (c j * symmVar (rGrid j) w f +
            (l'.map (fun m => c m * symmVar (rGrid m) w f)).sum)) :=
        hstep.add hF'_deriv
      refine ⟨hF_adm, hF_supp, hF_unif, ?_⟩
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      refine hsum.congr fun k => ?_
      dsimp only [F, F']
      ring

private lemma exp_neg_slope_tendsto {t : ℕ → ℝ} (ht_pos : ∀ k, 0 < t k)
    (ht_lim : Filter.Tendsto t Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => (Real.exp (-t k) - 1) / t k) Filter.atTop (nhds (-1)) := by
  have hderiv : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    simpa only [neg_zero, Real.exp_zero, one_mul] using h1.exp
  have hslope := hderiv.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Filter.Eventually.of_forall ht_pos))
  refine hslope.congr fun k => ?_
  dsimp only [Function.comp_def]
  rw [zero_add, neg_zero, Real.exp_zero, smul_eq_mul, div_eq_inv_mul]

lemma erosionMass_hasDerivAt_interval {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (i : Fin N_grid)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f)
    {u : ℝ} (hu : u ∈ Set.Ioo (uGrid i.castSucc) (uGrid i.succ)) :
    HasDerivAt (erosionMass P w f) (erosionDerivRhs P w i f u) u := by
  let g₀ : (Fin d → ℝ) → ℝ := weightedErode P w u f
  have hg₀_adm : Admissible g₀ := admissible_weightedErode P w u hf
  have hK : IsCompact (tsupport f) := hf.hasCompactSupport.isCompact
  have hf_supp : ∀ z ∉ tsupport f, f z = 0 := fun z hz =>
    Function.notMem_support.mp fun hs => hz (subset_tsupport f hs)
  have hg₀_supp : ∀ y ∉ tsupport f, g₀ y = 0 :=
    weightedErode_eq_zero_of_compl P w u (admissible_nonneg hf) hf_supp
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_contra h_not
    push Not at h_not
    have hgap : 0 < u - uGrid i.castSucc := sub_pos.mpr hu.1
    have h_exists : ∀ n : ℕ, ∃ v : ℝ, v < u ∧
        dist v u < min (1 / ((n : ℝ) + 1)) (u - uGrid i.castSucc) ∧
        ε ≤ dist (slope (erosionMass P w f) u v) (erosionDerivRhs P w i f u) :=
      fun n => h_not (min (1 / ((n : ℝ) + 1)) (u - uGrid i.castSucc)) (lt_min (by positivity) hgap)
    choose v hv_lt hv_dist hv_eps using h_exists
    have hv_gt : ∀ n, uGrid i.castSucc < v n := fun n => by
      have h1 := lt_of_lt_of_le (hv_dist n) (min_le_right _ _)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hv_lt n))] at h1
      linarith
    have hv_lim : Filter.Tendsto v Filter.atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
      refine ⟨M, fun n hn => ?_⟩
      have h1 := lt_of_lt_of_le (hv_dist n) (min_le_left _ _)
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact lt_trans h1 (lt_of_le_of_lt hdiv_le hM)
    let t : ℕ → ℝ := fun k => u - v k
    have ht_pos : ∀ k, 0 < t k := fun k => sub_pos.mpr (hv_lt k)
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := u)).sub hv_lim
    let g : ℕ → (Fin d → ℝ) → ℝ := fun k => weightedErode P w (v k) f
    have hg : ∀ k, Admissible (g k) := fun k => admissible_weightedErode P w (v k) hf
    have hsupp : ∀ k, ∀ y ∉ tsupport f, g k y = 0 := fun k =>
      weightedErode_eq_zero_of_compl P w (v k) (admissible_nonneg hf) hf_supp
    have hunif : TendstoUniformly g g₀ Filter.atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro η hη
      exact hv_lim.eventually
        ((Metric.tendstoUniformly_iff.mp (weightedErode_tendstoUniformly P w hf u)) η hη)
    obtain ⟨hF_adm, hF_supp, hF_unif, hF_deriv⟩ :=
      foldr_erode_mass_deriv_seq w hK hg hsupp hunif (fun j => cVal_nonneg P i j)
        ht_pos ht_lim (List.finRange M_grid)
    let F : ℕ → (Fin d → ℝ) → ℝ := fun k =>
      (List.finRange M_grid).foldr (fun j h => erode (rGrid j) (t k * P.cVal i j) w h) (g k)
    have hu_mass : ∀ k, erosionMass P w f u = Real.exp (-t k) * mass (F k) := fun k => by
      have heq : g₀ = fun y => Real.exp (-t k) * F k y := funext fun y =>
        weightedErode_semigroup P w i (le_of_lt (hv_gt k)) (le_of_lt (hv_lt k))
          (le_of_lt hu.2) hf y
      change mass g₀ = _
      rw [heq, mass_smul]
    have hslope_eq : ∀ k, slope (erosionMass P w f) u (v k) =
        ((Real.exp (-t k) - 1) / t k) * mass (F k) - (mass (g k) - mass (F k)) / t k := by
      intro k
      rw [slope_def_field, hu_mass k]
      have hvk : v k - u = -t k := by dsimp only [t]; ring
      rw [hvk, div_neg]
      dsimp only [erosionMass, g]
      ring
    have hlim_exp := exp_neg_slope_tendsto ht_pos ht_lim
    have hlim_mass : Filter.Tendsto (fun k => mass (F k)) Filter.atTop (nhds (mass g₀)) :=
      mass_tendsto_of_tendstoUniformly hK (fun k => (hF_adm k).continuous) hg₀_adm.continuous
        hF_supp hg₀_supp hF_unif
    have hlim_rhs : Filter.Tendsto
        (fun k => ((Real.exp (-t k) - 1) / t k) * mass (F k) - (mass (g k) - mass (F k)) / t k)
        Filter.atTop
        (nhds ((-1) * mass g₀ -
          ((List.finRange M_grid).map (fun j => P.cVal i j * symmVar (rGrid j) w g₀)).sum)) :=
      (hlim_exp.mul hlim_mass).sub hF_deriv
    have hrhs_eq :
        (-1) * mass g₀ -
          ((List.finRange M_grid).map (fun j => P.cVal i j * symmVar (rGrid j) w g₀)).sum =
        erosionDerivRhs P w i f u := by
      rw [← Fin.sum_univ_def (fun j => P.cVal i j * symmVar (rGrid j) w g₀)]
      unfold erosionDerivRhs erosionMass
      dsimp only [g₀]
      ring
    rw [hrhs_eq] at hlim_rhs
    have hlim_slope : Filter.Tendsto (fun k => slope (erosionMass P w f) u (v k)) Filter.atTop
        (nhds (erosionDerivRhs P w i f u)) :=
      hlim_rhs.congr fun k => (hslope_eq k).symm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_slope ε hε
    linarith [hN N le_rfl, hv_eps N]
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    by_contra h_not
    push Not at h_not
    have hgap : 0 < uGrid i.succ - u := sub_pos.mpr hu.2
    have h_exists : ∀ n : ℕ, ∃ v : ℝ, u < v ∧
        dist v u < min (1 / ((n : ℝ) + 1)) (uGrid i.succ - u) ∧
        ε ≤ dist (slope (erosionMass P w f) u v) (erosionDerivRhs P w i f u) :=
      fun n => h_not (min (1 / ((n : ℝ) + 1)) (uGrid i.succ - u)) (lt_min (by positivity) hgap)
    choose v hv_gt hv_dist hv_eps using h_exists
    have hv_lt : ∀ n, v n < uGrid i.succ := fun n => by
      have h1 := lt_of_lt_of_le (hv_dist n) (min_le_right _ _)
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hv_gt n))] at h1
      linarith
    have hv_lim : Filter.Tendsto v Filter.atTop (nhds u) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
      refine ⟨M, fun n hn => ?_⟩
      have h1 := lt_of_lt_of_le (hv_dist n) (min_le_left _ _)
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      exact lt_trans h1 (lt_of_le_of_lt hdiv_le hM)
    let t : ℕ → ℝ := fun k => v k - u
    have ht_pos : ∀ k, 0 < t k := fun k => sub_pos.mpr (hv_gt k)
    have ht_lim : Filter.Tendsto t Filter.atTop (nhds 0) := by
      simpa only [sub_self] using hv_lim.sub (tendsto_const_nhds (x := u))
    let g : ℕ → (Fin d → ℝ) → ℝ := fun _ => g₀
    have hg : ∀ k, Admissible (g k) := fun _ => hg₀_adm
    have hsupp : ∀ k, ∀ y ∉ tsupport f, g k y = 0 := fun _ => hg₀_supp
    have hunif : TendstoUniformly g g₀ Filter.atTop :=
      Metric.tendstoUniformly_iff.mpr fun η hη =>
        Filter.Eventually.of_forall fun _ y => by
          dsimp only [g]
          rw [dist_self]
          exact hη
    obtain ⟨hF_adm, hF_supp, hF_unif, hF_deriv⟩ :=
      foldr_erode_mass_deriv_seq w hK hg hsupp hunif (fun j => cVal_nonneg P i j)
        ht_pos ht_lim (List.finRange M_grid)
    let F : ℕ → (Fin d → ℝ) → ℝ := fun k =>
      (List.finRange M_grid).foldr (fun j h => erode (rGrid j) (t k * P.cVal i j) w h) (g k)
    have hv_mass : ∀ k, erosionMass P w f (v k) = Real.exp (-t k) * mass (F k) := fun k => by
      have heq : weightedErode P w (v k) f = fun y => Real.exp (-t k) * F k y := funext fun y =>
        weightedErode_semigroup P w i (le_of_lt hu.1) (le_of_lt (hv_gt k))
          (le_of_lt (hv_lt k)) hf y
      dsimp only [erosionMass]
      rw [heq, mass_smul]
    have hslope_eq : ∀ k, slope (erosionMass P w f) u (v k) =
        ((Real.exp (-t k) - 1) / t k) * mass (F k) - (mass (g k) - mass (F k)) / t k := by
      intro k
      rw [slope_def_field, hv_mass k]
      have hvk : v k - u = t k := rfl
      rw [hvk]
      change (Real.exp (-t k) * mass (F k) - mass g₀) / t k = _
      dsimp only [g]
      ring
    have hlim_exp := exp_neg_slope_tendsto ht_pos ht_lim
    have hlim_mass : Filter.Tendsto (fun k => mass (F k)) Filter.atTop (nhds (mass g₀)) :=
      mass_tendsto_of_tendstoUniformly hK (fun k => (hF_adm k).continuous) hg₀_adm.continuous
        hF_supp hg₀_supp hF_unif
    have hlim_rhs : Filter.Tendsto
        (fun k => ((Real.exp (-t k) - 1) / t k) * mass (F k) - (mass (g k) - mass (F k)) / t k)
        Filter.atTop
        (nhds ((-1) * mass g₀ -
          ((List.finRange M_grid).map (fun j => P.cVal i j * symmVar (rGrid j) w g₀)).sum)) :=
      (hlim_exp.mul hlim_mass).sub hF_deriv
    have hrhs_eq :
        (-1) * mass g₀ -
          ((List.finRange M_grid).map (fun j => P.cVal i j * symmVar (rGrid j) w g₀)).sum =
        erosionDerivRhs P w i f u := by
      rw [← Fin.sum_univ_def (fun j => P.cVal i j * symmVar (rGrid j) w g₀)]
      unfold erosionDerivRhs erosionMass
      dsimp only [g₀]
      ring
    rw [hrhs_eq] at hlim_rhs
    have hlim_slope : Filter.Tendsto (fun k => slope (erosionMass P w f) u (v k)) Filter.atTop
        (nhds (erosionDerivRhs P w i f u)) :=
      hlim_rhs.congr fun k => (hslope_eq k).symm
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_slope ε hε
    linarith [hN N le_rfl, hv_eps N]

lemma erosionMass_sub_eq_integral {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (i : Fin N_grid)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    erosionMass P w f (uGrid i.succ) - erosionMass P w f (uGrid i.castSucc) =
      ∫ u in (uGrid i.castSucc)..(uGrid i.succ), erosionDerivRhs P w i f u := by
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  have hcont_f : ContinuousOn (erosionMass P w f) (Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :=
    (erosionMass_continuous P w hf).continuousOn
  have hderiv : ∀ u ∈ Set.Ioo (uGrid i.castSucc) (uGrid i.succ),
      HasDerivAt (erosionMass P w f) (erosionDerivRhs P w i f u) u := fun u hu =>
    erosionMass_hasDerivAt_interval P w i hf hu
  have hint : IntervalIntegrable (erosionDerivRhs P w i f) volume (uGrid i.castSucc) (uGrid i.succ) :=
    (erosionDerivRhs_continuous P w i hf).intervalIntegrable _ _
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont_f hderiv hint).symm

end KomlosConjecture.Profile.WeightedErosion

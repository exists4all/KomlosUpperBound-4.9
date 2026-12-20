import Main.Analysis.LogConcave
import Main.Analysis.Admissible
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Analysis.Operators

open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Analysis.Admissible

noncomputable def erode {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  sInf ((fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a)

noncomputable def erodePlus {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  sInf ((fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a)

noncomputable def dilate {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  sSup ((fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a)

noncomputable def dilatePlus {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (y : Fin d → ℝ) : ℝ :=
  sSup ((fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) '' Set.Icc 0 a)

lemma continuous_sInf_image_compact {d : ℕ} {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : (Fin d → ℝ) → ℝ → ℝ} (hΦ : Continuous (fun p : (Fin d → ℝ) × ℝ => Φ p.1 p.2)) :
    Continuous (fun y => sInf ((Φ y) '' K)) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  have hBK : IsCompact (Metric.closedBall y₀ 1 ×ˢ K) :=
    (isCompact_closedBall y₀ 1).prod hK
  have huc : UniformContinuousOn (fun p : (Fin d → ℝ) × ℝ => Φ p.1 p.2)
      (Metric.closedBall y₀ 1 ×ˢ K) :=
    hBK.uniformContinuousOn_of_continuous hΦ.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, ?_⟩
  intro y hy
  have hy1 : dist y y₀ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyδ : dist y y₀ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hyB : y ∈ Metric.closedBall y₀ 1 := Metric.mem_closedBall.mpr hy1.le
  have hy₀B : y₀ ∈ Metric.closedBall y₀ 1 :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; exact zero_le_one)
  have hclose : ∀ s ∈ K, |Φ y s - Φ y₀ s| < ε / 2 := by
    intro s hs
    have hdist_prod : dist (y, s) (y₀, s) < δ₁ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hyδ hδ₁
    have hdist_val := hδ₁_spec (y, s) ⟨hyB, hs⟩ (y₀, s) ⟨hy₀B, hs⟩ hdist_prod
    rwa [Real.dist_eq] at hdist_val
  have hcont_y : Continuous (Φ y) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hcont_y₀ : Continuous (Φ y₀) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hbdd_y : BddBelow ((Φ y) '' K) := (hK.image hcont_y).bddBelow
  have hbdd_y₀ : BddBelow ((Φ y₀) '' K) := (hK.image hcont_y₀).bddBelow
  have hle₁ : sInf ((Φ y₀) '' K) - ε / 2 ≤ sInf ((Φ y) '' K) := by
    refine le_csInf (hK_ne.image (Φ y)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : sInf ((Φ y₀) '' K) ≤ Φ y₀ s := csInf_le hbdd_y₀ ⟨s, hs, rfl⟩
    have h₂ : |Φ y s - Φ y₀ s| < ε / 2 := hclose s hs
    linarith [(abs_lt.mp h₂).1]
  have hle₂ : sInf ((Φ y) '' K) - ε / 2 ≤ sInf ((Φ y₀) '' K) := by
    refine le_csInf (hK_ne.image (Φ y₀)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : sInf ((Φ y) '' K) ≤ Φ y s := csInf_le hbdd_y ⟨s, hs, rfl⟩
    have h₂ : |Φ y s - Φ y₀ s| < ε / 2 := hclose s hs
    linarith [(abs_lt.mp h₂).2]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma continuous_sSup_image_compact {d : ℕ} {K : Set ℝ} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {Φ : (Fin d → ℝ) → ℝ → ℝ} (hΦ : Continuous (fun p : (Fin d → ℝ) × ℝ => Φ p.1 p.2)) :
    Continuous (fun y => sSup ((Φ y) '' K)) := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  have hBK : IsCompact (Metric.closedBall y₀ 1 ×ˢ K) :=
    (isCompact_closedBall y₀ 1).prod hK
  have huc : UniformContinuousOn (fun p : (Fin d → ℝ) × ℝ => Φ p.1 p.2)
      (Metric.closedBall y₀ 1 ×ˢ K) :=
    hBK.uniformContinuousOn_of_continuous hΦ.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, ?_⟩
  intro y hy
  have hy1 : dist y y₀ < 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyδ : dist y y₀ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hyB : y ∈ Metric.closedBall y₀ 1 := Metric.mem_closedBall.mpr hy1.le
  have hy₀B : y₀ ∈ Metric.closedBall y₀ 1 :=
    Metric.mem_closedBall.mpr (by rw [dist_self]; exact zero_le_one)
  have hclose : ∀ s ∈ K, |Φ y s - Φ y₀ s| < ε / 2 := by
    intro s hs
    have hdist_prod : dist (y, s) (y₀, s) < δ₁ := by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hyδ hδ₁
    have hdist_val := hδ₁_spec (y, s) ⟨hyB, hs⟩ (y₀, s) ⟨hy₀B, hs⟩ hdist_prod
    rwa [Real.dist_eq] at hdist_val
  have hcont_y : Continuous (Φ y) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hcont_y₀ : Continuous (Φ y₀) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hbdd_y : BddAbove ((Φ y) '' K) := (hK.image hcont_y).bddAbove
  have hbdd_y₀ : BddAbove ((Φ y₀) '' K) := (hK.image hcont_y₀).bddAbove
  have hle₁ : sSup ((Φ y) '' K) ≤ sSup ((Φ y₀) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image (Φ y)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : Φ y₀ s ≤ sSup ((Φ y₀) '' K) := le_csSup hbdd_y₀ ⟨s, hs, rfl⟩
    have h₂ : |Φ y s - Φ y₀ s| < ε / 2 := hclose s hs
    linarith [(abs_lt.mp h₂).2]
  have hle₂ : sSup ((Φ y₀) '' K) ≤ sSup ((Φ y) '' K) + ε / 2 := by
    refine csSup_le (hK_ne.image (Φ y₀)) ?_
    rintro _ ⟨s, hs, rfl⟩
    have h₁ : Φ y s ≤ sSup ((Φ y) '' K) := le_csSup hbdd_y ⟨s, hs, rfl⟩
    have h₂ : |Φ y s - Φ y₀ s| < ε / 2 := hclose s hs
    linarith [(abs_lt.mp h₂).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma continuous_erode {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Continuous (erode r a w f) := by
  refine continuous_sInf_image_compact isCompact_Icc (Set.nonempty_Icc.mpr (by linarith)) ?_
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp continuous_snd).mul
    (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma continuous_erodePlus {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Continuous (erodePlus r a w f) := by
  refine continuous_sInf_image_compact isCompact_Icc (Set.nonempty_Icc.mpr ha) ?_
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp continuous_snd).mul
    (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma continuous_dilate {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Continuous (dilate r a w f) := by
  refine continuous_sSup_image_compact isCompact_Icc (Set.nonempty_Icc.mpr (by linarith)) ?_
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).comp continuous_snd).mul
    (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma continuous_dilatePlus {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Continuous (dilatePlus r a w f) := by
  refine continuous_sSup_image_compact isCompact_Icc (Set.nonempty_Icc.mpr ha) ?_
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp continuous_snd).mul
    (hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)))

lemma erode_exists_mem {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc (-a) a, erode r a w f y = Real.exp (r * |s|) * f (y + s • w) := by
  let g : ℝ → ℝ := fun s => Real.exp (r * |s|) * f (y + s • w)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hne : (Set.Icc (-a) a).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  have hmin' : ∀ s ∈ Set.Icc (-a) a, g s₀ ≤ g s := Filter.eventually_principal.mp hmin
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨g s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs⟩ ⟨s₀, hs₀, rfl⟩
  · exact le_csInf (hne.image g) (by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs)

lemma erodePlus_exists_mem {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc 0 a, erodePlus r a w f y = Real.exp (r * s) * f (y + s • w) := by
  let g : ℝ → ℝ := fun s => Real.exp (r * s) * f (y + s • w)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hne : (Set.Icc 0 a).Nonempty := Set.nonempty_Icc.mpr ha
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hg.continuousOn
  have hmin' : ∀ s ∈ Set.Icc 0 a, g s₀ ≤ g s := Filter.eventually_principal.mp hmin
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csInf_le ⟨g s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs⟩ ⟨s₀, hs₀, rfl⟩
  · exact le_csInf (hne.image g) (by rintro _ ⟨s, hs, rfl⟩; exact hmin' s hs)

lemma dilate_exists_mem {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc (-a) a, dilate r a w f y = Real.exp (-r * |s|) * f (y + s • w) := by
  let g : ℝ → ℝ := fun s => Real.exp (-r * |s|) * f (y + s • w)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hne : (Set.Icc (-a) a).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  have hmax' : ∀ s ∈ Set.Icc (-a) a, g s ≤ g s₀ := Filter.eventually_principal.mp hmax
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image g) (by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs)
  · exact le_csSup ⟨g s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs⟩ ⟨s₀, hs₀, rfl⟩

lemma dilatePlus_exists_mem {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc 0 a, dilatePlus r a w f y = Real.exp (-r * s) * f (y + s • w) := by
  let g : ℝ → ℝ := fun s => Real.exp (-r * s) * f (y + s • w)
  have hg : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hne : (Set.Icc 0 a).Nonempty := Set.nonempty_Icc.mpr ha
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg.continuousOn
  have hmax' : ∀ s ∈ Set.Icc 0 a, g s ≤ g s₀ := Filter.eventually_principal.mp hmax
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image g) (by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs)
  · exact le_csSup ⟨g s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs⟩ ⟨s₀, hs₀, rfl⟩

lemma erode_nonneg {d : ℕ} {r a : ℝ} {w : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : 0 ≤ erode r a w f y := by
  apply Real.sInf_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact mul_nonneg (Real.exp_nonneg _) (hf _)

lemma erodePlus_nonneg {d : ℕ} {r a : ℝ} {w : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : 0 ≤ erodePlus r a w f y := by
  apply Real.sInf_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact mul_nonneg (Real.exp_nonneg _) (hf _)

lemma dilate_nonneg {d : ℕ} {r a : ℝ} {w : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : 0 ≤ dilate r a w f y := by
  apply Real.sSup_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact mul_nonneg (Real.exp_nonneg _) (hf _)

lemma dilatePlus_nonneg {d : ℕ} {r a : ℝ} {w : Fin d → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : 0 ≤ dilatePlus r a w f y := by
  apply Real.sSup_nonneg
  rintro _ ⟨s, _, rfl⟩
  exact mul_nonneg (Real.exp_nonneg _) (hf _)

lemma erode_le_self {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : erode r a w f y ≤ f y := by
  have hbdd : BddBelow ((fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a) :=
    ⟨0, by rintro _ ⟨s, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf _)⟩
  have hmem : f y ∈ (fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a :=
    ⟨0, ⟨by linarith, ha⟩, by simp⟩
  exact csInf_le hbdd hmem

lemma erodePlus_le_self {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ z, 0 ≤ f z) (y : Fin d → ℝ) : erodePlus r a w f y ≤ f y := by
  have hbdd : BddBelow ((fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a) :=
    ⟨0, by rintro _ ⟨s, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf _)⟩
  have hmem : f y ∈ (fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a :=
    ⟨0, ⟨le_rfl, ha⟩, by simp⟩
  exact csInf_le hbdd hmem

lemma self_le_dilate {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (y : Fin d → ℝ) : f y ≤ dilate r a w f y := by
  have hψ : Continuous (fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a) :=
    (isCompact_Icc.image hψ).bddAbove
  have hmem : f y ∈ (fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a :=
    ⟨0, ⟨by linarith, ha⟩, by simp⟩
  exact le_csSup hbdd hmem

lemma self_le_dilatePlus {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) (y : Fin d → ℝ) : f y ≤ dilatePlus r a w f y := by
  have hψ : Continuous (fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) '' Set.Icc 0 a) :=
    (isCompact_Icc.image hψ).bddAbove
  have hmem : f y ∈ (fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) '' Set.Icc 0 a :=
    ⟨0, ⟨le_rfl, ha⟩, by simp⟩
  exact le_csSup hbdd hmem

lemma erode_zero_radius {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    erode r 0 w f = f := by
  funext y
  unfold erode
  rw [neg_zero, Set.Icc_self, Set.image_singleton, csInf_singleton]
  simp

lemma erodePlus_zero_radius {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    erodePlus r 0 w f = f := by
  funext y
  unfold erodePlus
  rw [Set.Icc_self, Set.image_singleton, csInf_singleton]
  simp

lemma dilate_zero_radius {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    dilate r 0 w f = f := by
  funext y
  unfold dilate
  rw [neg_zero, Set.Icc_self, Set.image_singleton, csSup_singleton]
  simp

lemma dilatePlus_zero_radius {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) :
    dilatePlus r 0 w f = f := by
  funext y
  unfold dilatePlus
  rw [Set.Icc_self, Set.image_singleton, csSup_singleton]
  simp

lemma erode_eq_zero_of_compl {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ z, 0 ≤ f z) {K : Set (Fin d → ℝ)}
    (hK : ∀ z ∉ K, f z = 0) {y : Fin d → ℝ} (hy : y ∉ K) :
    erode r a w f y = 0 := by
  refine le_antisymm ?_ (erode_nonneg hf y)
  calc
    erode r a w f y ≤ f y := erode_le_self ha w hf y
    _ = 0 := hK y hy

lemma erodePlus_eq_zero_of_compl {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ z, 0 ≤ f z) {K : Set (Fin d → ℝ)}
    (hK : ∀ z ∉ K, f z = 0) {y : Fin d → ℝ} (hy : y ∉ K) :
    erodePlus r a w f y = 0 := by
  refine le_antisymm ?_ (erodePlus_nonneg hf y)
  calc
    erodePlus r a w f y ≤ f y := erodePlus_le_self ha w hf y
    _ = 0 := hK y hy

lemma dilate_eq_zero_of_compl {d : ℕ} {r a A : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)} (hK : ∀ z ∉ K, f z = 0)
    {y : Fin d → ℝ}
    (hy : y ∉ Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-A) A)) :
    dilate r a w f y = 0 := by
  have hy0 : y ∉ K := fun hmem =>
    hy (Set.mem_image2.mpr ⟨y, hmem, 0, ⟨0, ⟨by linarith, by linarith⟩, by simp⟩, add_zero y⟩)
  unfold dilate
  have himg : (fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a = {0} := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hysw : y + s • w ∉ K := by
        intro hmem
        apply hy
        refine Set.mem_image2.mpr ⟨y + s • w, hmem, (-s) • w,
          ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, ?_⟩
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hK _ hysw, mul_zero]
    · rintro rfl
      refine ⟨0, ⟨by linarith, ha⟩, ?_⟩
      simp [hK y hy0]
  rw [himg, csSup_singleton]

lemma dilatePlus_eq_zero_of_compl {d : ℕ} {r a A : ℝ} (ha : 0 ≤ a) (haA : a ≤ A) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)} (hK : ∀ z ∉ K, f z = 0)
    {y : Fin d → ℝ}
    (hy : y ∉ Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-A) A)) :
    dilatePlus r a w f y = 0 := by
  have hy0 : y ∉ K := fun hmem =>
    hy (Set.mem_image2.mpr ⟨y, hmem, 0, ⟨0, ⟨by linarith, by linarith⟩, by simp⟩, add_zero y⟩)
  unfold dilatePlus
  have himg : (fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) '' Set.Icc 0 a = {0} := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hysw : y + s • w ∉ K := by
        intro hmem
        apply hy
        refine Set.mem_image2.mpr ⟨y + s • w, hmem, (-s) • w,
          ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, ?_⟩
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hK _ hysw, mul_zero]
    · rintro rfl
      refine ⟨0, ⟨le_rfl, ha⟩, ?_⟩
      simp [hK y hy0]
  rw [himg, csSup_singleton]

lemma isCompact_dilate_support {d : ℕ} (A : ℝ) (w : Fin d → ℝ) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) :
    IsCompact (Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-A) A)) := by
  let L : Set (Fin d → ℝ) := (fun s : ℝ => (-s) • w) '' Set.Icc (-A) A
  have hL : IsCompact L := isCompact_Icc.image (continuous_neg.smul continuous_const)
  have heq : Set.image2 (· + ·) K L =
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) '' (K ×ˢ L) := by
    ext z
    constructor
    · rw [Set.mem_image2]
      rintro ⟨x, hx, u, hu, rfl⟩
      exact ⟨(x, u), ⟨hx, hu⟩, rfl⟩
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      exact Set.mem_image2.mpr ⟨x, hx, u, hu, rfl⟩
  rw [heq]
  exact (hK.prod hL).image continuous_add

lemma admissible_erode {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Admissible (erode r a w f) where
  continuous := continuous_erode ha w hf.continuous
  hasCompactSupport := by
    refine HasCompactSupport.intro hf.hasCompactSupport.isCompact fun y hy => ?_
    refine erode_eq_zero_of_compl ha w (admissible_nonneg hf) ?_ hy
    intro z hz
    exact Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
  logConcave := by
    have : Nonempty (Set.Icc (-a) a) := ⟨⟨0, by linarith, ha⟩⟩
    have heq : erode r a w f =
        fun y => ⨅ s : Set.Icc (-a) a, Real.exp (r * |(s : ℝ)|) * f (y + (s : ℝ) • w) := by
      ext y
      exact sInf_image'
    rw [heq]
    refine logConcave_iInf fun s => ?_
    exact logConcave_smul (Real.exp_nonneg _) (logConcave_comp_add ((s : ℝ) • w) hf.logConcave)

lemma admissible_erodePlus {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Admissible (erodePlus r a w f) where
  continuous := continuous_erodePlus ha w hf.continuous
  hasCompactSupport := by
    refine HasCompactSupport.intro hf.hasCompactSupport.isCompact fun y hy => ?_
    refine erodePlus_eq_zero_of_compl ha w (admissible_nonneg hf) ?_ hy
    intro z hz
    exact Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
  logConcave := by
    have : Nonempty (Set.Icc 0 a) := ⟨⟨0, le_rfl, ha⟩⟩
    have heq : erodePlus r a w f =
        fun y => ⨅ s : Set.Icc 0 a, Real.exp (r * (s : ℝ)) * f (y + (s : ℝ) • w) := by
      ext y
      exact sInf_image'
    rw [heq]
    refine logConcave_iInf fun s => ?_
    exact logConcave_smul (Real.exp_nonneg _) (logConcave_comp_add ((s : ℝ) • w) hf.logConcave)

lemma admissible_dilate {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Admissible (dilate r a w f) where
  continuous := continuous_dilate ha w hf.continuous
  hasCompactSupport := by
    have hK := isCompact_dilate_support a w hf.hasCompactSupport.isCompact
    refine HasCompactSupport.intro hK fun y hy => ?_
    refine dilate_eq_zero_of_compl ha le_rfl w (fun z hz => ?_) hy
    exact Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
  logConcave := by
    refine ⟨dilate_nonneg (admissible_nonneg hf), fun x y t ht0 ht1 => ?_⟩
    obtain ⟨sx, hsx, hdx⟩ := dilate_exists_mem ha w hf.continuous x
    obtain ⟨sy, hsy, hdy⟩ := dilate_exists_mem ha w hf.continuous y
    let st : ℝ := (1 - t) * sx + t * sy
    have hst : st ∈ Set.Icc (-a) a := by
      have h1t : 0 ≤ 1 - t := by linarith
      constructor
      · calc
          -a = (1 - t) * (-a) + t * (-a) := by ring
          _ ≤ (1 - t) * sx + t * sy :=
              add_le_add (mul_le_mul_of_nonneg_left hsx.1 h1t)
                (mul_le_mul_of_nonneg_left hsy.1 ht0.le)
      · calc
          (1 - t) * sx + t * sy
            ≤ (1 - t) * a + t * a :=
              add_le_add (mul_le_mul_of_nonneg_left hsx.2 h1t)
                (mul_le_mul_of_nonneg_left hsy.2 ht0.le)
          _ = a := by ring
    have harg : ((1 - t) • x + t • y) + st • w =
        (1 - t) • (x + sx • w) + t • (y + sy • w) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, st]
      ring
    have hexp_lc := (logConcave_exp_neg_abs hr).2 sx sy t ht0 ht1
    simp only [smul_eq_mul] at hexp_lc
    have hf_lc := hf.logConcave.2 (x + sx • w) (y + sy • w) t ht0 ht1
    have hψ : Continuous
        (fun s : ℝ => Real.exp (-r * |s|) * f (((1 - t) • x + t • y) + s • w)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove ((fun s : ℝ => Real.exp (-r * |s|) *
        f (((1 - t) • x + t • y) + s • w)) '' Set.Icc (-a) a) :=
      (isCompact_Icc.image hψ).bddAbove
    have hle_sup : Real.exp (-r * |st|) * f (((1 - t) • x + t • y) + st • w) ≤
        dilate r a w f ((1 - t) • x + t • y) :=
      le_csSup hbdd ⟨st, hst, rfl⟩
    have hfx_nn : 0 ≤ f (x + sx • w) := admissible_nonneg hf _
    have hfy_nn : 0 ≤ f (y + sy • w) := admissible_nonneg hf _
    calc
      (dilate r a w f x) ^ (1 - t) * (dilate r a w f y) ^ t
        = (Real.exp (-r * |sx|) * f (x + sx • w)) ^ (1 - t) *
            (Real.exp (-r * |sy|) * f (y + sy • w)) ^ t := by rw [hdx, hdy]
      _ = ((Real.exp (-r * |sx|)) ^ (1 - t) * (f (x + sx • w)) ^ (1 - t)) *
            ((Real.exp (-r * |sy|)) ^ t * (f (y + sy • w)) ^ t) := by
          rw [Real.mul_rpow (Real.exp_nonneg _) hfx_nn, Real.mul_rpow (Real.exp_nonneg _) hfy_nn]
      _ = ((Real.exp (-r * |sx|)) ^ (1 - t) * (Real.exp (-r * |sy|)) ^ t) *
            ((f (x + sx • w)) ^ (1 - t) * (f (y + sy • w)) ^ t) := by ring
      _ ≤ Real.exp (-r * |st|) * f ((1 - t) • (x + sx • w) + t • (y + sy • w)) := by
          apply mul_le_mul hexp_lc hf_lc
          · exact mul_nonneg (Real.rpow_nonneg hfx_nn _) (Real.rpow_nonneg hfy_nn _)
          · exact Real.exp_nonneg _
      _ = Real.exp (-r * |st|) * f (((1 - t) • x + t • y) + st • w) := by rw [harg]
      _ ≤ dilate r a w f ((1 - t) • x + t • y) := hle_sup

lemma admissible_dilatePlus {d : ℕ} {r a : ℝ} (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) : Admissible (dilatePlus r a w f) where
  continuous := continuous_dilatePlus ha w hf.continuous
  hasCompactSupport := by
    have hK := isCompact_dilate_support a w hf.hasCompactSupport.isCompact
    refine HasCompactSupport.intro hK fun y hy => ?_
    refine dilatePlus_eq_zero_of_compl ha le_rfl w (fun z hz => ?_) hy
    exact Function.notMem_support.mp fun hsup => hz (subset_tsupport f hsup)
  logConcave := by
    refine ⟨dilatePlus_nonneg (admissible_nonneg hf), fun x y t ht0 ht1 => ?_⟩
    obtain ⟨sx, hsx, hdx⟩ := dilatePlus_exists_mem ha w hf.continuous x
    obtain ⟨sy, hsy, hdy⟩ := dilatePlus_exists_mem ha w hf.continuous y
    let st : ℝ := (1 - t) * sx + t * sy
    have hst : st ∈ Set.Icc 0 a := by
      have h1t : 0 ≤ 1 - t := by linarith
      constructor
      · exact add_nonneg (mul_nonneg h1t hsx.1) (mul_nonneg ht0.le hsy.1)
      · calc
          (1 - t) * sx + t * sy
            ≤ (1 - t) * a + t * a :=
              add_le_add (mul_le_mul_of_nonneg_left hsx.2 h1t)
                (mul_le_mul_of_nonneg_left hsy.2 ht0.le)
          _ = a := by ring
    have harg : ((1 - t) • x + t • y) + st • w =
        (1 - t) • (x + sx • w) + t • (y + sy • w) := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, st]
      ring
    have hexp_eq : (Real.exp (-r * sx)) ^ (1 - t) * (Real.exp (-r * sy)) ^ t =
        Real.exp (-r * st) := by
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1
      dsimp only [st]
      ring
    have hf_lc := hf.logConcave.2 (x + sx • w) (y + sy • w) t ht0 ht1
    have hψ : Continuous
        (fun s : ℝ => Real.exp (-r * s) * f (((1 - t) • x + t • y) + s • w)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove ((fun s : ℝ => Real.exp (-r * s) *
        f (((1 - t) • x + t • y) + s • w)) '' Set.Icc 0 a) :=
      (isCompact_Icc.image hψ).bddAbove
    have hle_sup : Real.exp (-r * st) * f (((1 - t) • x + t • y) + st • w) ≤
        dilatePlus r a w f ((1 - t) • x + t • y) :=
      le_csSup hbdd ⟨st, hst, rfl⟩
    have hfx_nn : 0 ≤ f (x + sx • w) := admissible_nonneg hf _
    have hfy_nn : 0 ≤ f (y + sy • w) := admissible_nonneg hf _
    calc
      (dilatePlus r a w f x) ^ (1 - t) * (dilatePlus r a w f y) ^ t
        = (Real.exp (-r * sx) * f (x + sx • w)) ^ (1 - t) *
            (Real.exp (-r * sy) * f (y + sy • w)) ^ t := by rw [hdx, hdy]
      _ = ((Real.exp (-r * sx)) ^ (1 - t) * (f (x + sx • w)) ^ (1 - t)) *
            ((Real.exp (-r * sy)) ^ t * (f (y + sy • w)) ^ t) := by
          rw [Real.mul_rpow (Real.exp_nonneg _) hfx_nn, Real.mul_rpow (Real.exp_nonneg _) hfy_nn]
      _ = ((Real.exp (-r * sx)) ^ (1 - t) * (Real.exp (-r * sy)) ^ t) *
            ((f (x + sx • w)) ^ (1 - t) * (f (y + sy • w)) ^ t) := by ring
      _ = Real.exp (-r * st) * ((f (x + sx • w)) ^ (1 - t) * (f (y + sy • w)) ^ t) := by
          rw [hexp_eq]
      _ ≤ Real.exp (-r * st) * f ((1 - t) • (x + sx • w) + t • (y + sy • w)) :=
          mul_le_mul_of_nonneg_left hf_lc (Real.exp_nonneg _)
      _ = Real.exp (-r * st) * f (((1 - t) • x + t • y) + st • w) := by rw [harg]
      _ ≤ dilatePlus r a w f ((1 - t) • x + t • y) := hle_sup

lemma evenFun_erode {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : EvenFun f) : EvenFun (erode r a w f) := by
  intro y
  unfold erode
  have heq : (fun s : ℝ => Real.exp (r * |s|) * f (-y + s • w)) '' Set.Icc (-a) a =
      (fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : y + (-s) • w = -(-y + s • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [abs_neg, harg, hf (-y + s • w)]
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : -y + (-s) • w = -(y + s • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [abs_neg, harg, hf (y + s • w)]
  rw [heq]

lemma evenFun_dilate {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ}
    (hf : EvenFun f) : EvenFun (dilate r a w f) := by
  intro y
  unfold dilate
  have heq : (fun s : ℝ => Real.exp (-r * |s|) * f (-y + s • w)) '' Set.Icc (-a) a =
      (fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : y + (-s) • w = -(-y + s • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [abs_neg, harg, hf (-y + s • w)]
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : -y + (-s) • w = -(y + s • w) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
      rw [abs_neg, harg, hf (y + s • w)]
  rw [heq]

lemma erode_mono {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) (y : Fin d → ℝ) :
    erode r a w f y ≤ erode r a w g y := by
  by_cases ha : 0 ≤ a
  · have hne : (Set.Icc (-a) a).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    have hbdd : BddBelow ((fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a) :=
      ⟨0, by rintro _ ⟨s, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle : Real.exp (r * |s|) * f (y + s • w) ≤ Real.exp (r * |s|) * g (y + s • w) :=
      mul_le_mul_of_nonneg_left (hfg _) (Real.exp_nonneg _)
    exact le_trans (csInf_le hbdd ⟨s, hs, rfl⟩) hle
  · have hempty : Set.Icc (-a) a = ∅ := Set.Icc_eq_empty (by linarith)
    simp [erode, hempty]

lemma erodePlus_mono {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf_nn : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) (y : Fin d → ℝ) :
    erodePlus r a w f y ≤ erodePlus r a w g y := by
  by_cases ha : 0 ≤ a
  · have hne : (Set.Icc 0 a).Nonempty := Set.nonempty_Icc.mpr ha
    have hbdd : BddBelow ((fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a) :=
      ⟨0, by rintro _ ⟨s, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle : Real.exp (r * s) * f (y + s • w) ≤ Real.exp (r * s) * g (y + s • w) :=
      mul_le_mul_of_nonneg_left (hfg _) (Real.exp_nonneg _)
    exact le_trans (csInf_le hbdd ⟨s, hs, rfl⟩) hle
  · have hempty : Set.Icc 0 a = ∅ := Set.Icc_eq_empty ha
    simp [erodePlus, hempty]

lemma dilate_mono {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hfg : ∀ z, f z ≤ g z) (y : Fin d → ℝ) :
    dilate r a w f y ≤ dilate r a w g y := by
  by_cases ha : 0 ≤ a
  · have hne : (Set.Icc (-a) a).Nonempty := Set.nonempty_Icc.mpr (by linarith)
    let ψ : ℝ → ℝ := fun s => Real.exp (-r * |s|) * g (y + s • w)
    have hψ : Continuous ψ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
        (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove (ψ '' Set.Icc (-a) a) := (isCompact_Icc.image hψ).bddAbove
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle : Real.exp (-r * |s|) * f (y + s • w) ≤ ψ s :=
      mul_le_mul_of_nonneg_left (hfg _) (Real.exp_nonneg _)
    exact le_trans hle (le_csSup hbdd ⟨s, hs, rfl⟩)
  · have hempty : Set.Icc (-a) a = ∅ := Set.Icc_eq_empty (by linarith)
    simp [dilate, hempty]

lemma dilatePlus_mono {d : ℕ} (r a : ℝ) (w : Fin d → ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hg : Continuous g) (hfg : ∀ z, f z ≤ g z) (y : Fin d → ℝ) :
    dilatePlus r a w f y ≤ dilatePlus r a w g y := by
  by_cases ha : 0 ≤ a
  · have hne : (Set.Icc 0 a).Nonempty := Set.nonempty_Icc.mpr ha
    let ψ : ℝ → ℝ := fun s => Real.exp (-r * s) * g (y + s • w)
    have hψ : Continuous ψ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove (ψ '' Set.Icc 0 a) := (isCompact_Icc.image hψ).bddAbove
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hle : Real.exp (-r * s) * f (y + s • w) ≤ ψ s :=
      mul_le_mul_of_nonneg_left (hfg _) (Real.exp_nonneg _)
    exact le_trans hle (le_csSup hbdd ⟨s, hs, rfl⟩)
  · have hempty : Set.Icc 0 a = ∅ := Set.Icc_eq_empty ha
    simp [dilatePlus, hempty]

private lemma real_sInf_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    sInf ((fun x => c * x) '' S) = c * sInf S := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [Real.sInf_empty]
    · obtain ⟨x₀, hx₀⟩ := hS
      have himg : (fun x : ℝ => (0 : ℝ) * x) '' S = {0} := by
        ext v
        simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨x₀, hx₀, rfl⟩
      rw [himg, csInf_singleton, zero_mul]
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [Real.sInf_empty]
    · by_cases hB : BddBelow S
      · obtain ⟨m, hm⟩ := hB
        have hB_img : BddBelow ((fun x => c * x) '' S) :=
          ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) hc_pos.le⟩
        refine le_antisymm ?_ ?_
        · rw [mul_comm c (sInf S), ← div_le_iff₀ hc_pos]
          refine le_csInf hS fun x hx => (div_le_iff₀ hc_pos).mpr ?_
          rw [mul_comm x c]
          exact csInf_le hB_img ⟨x, hx, rfl⟩
        · refine le_csInf (hS.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (csInf_le ⟨m, hm⟩ hx) hc_pos.le
      · have hB_img : ¬ BddBelow ((fun x => c * x) '' S) := by
          rintro ⟨m, hm⟩
          apply hB
          refine ⟨m / c, fun x hx => (div_le_iff₀ hc_pos).mpr ?_⟩
          rw [mul_comm x c]
          exact hm ⟨x, hx, rfl⟩
        rw [Real.sInf_of_not_bddBelow hB_img, Real.sInf_of_not_bddBelow hB, mul_zero]

private lemma real_sSup_mul_nonneg {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    sSup ((fun x => c * x) '' S) = c * sSup S := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [Real.sSup_empty]
    · obtain ⟨x₀, hx₀⟩ := hS
      have himg : (fun x : ℝ => (0 : ℝ) * x) '' S = {0} := by
        ext v
        simp only [Set.mem_image, zero_mul, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨x₀, hx₀, rfl⟩
      rw [himg, csSup_singleton, zero_mul]
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [Real.sSup_empty]
    · by_cases hB : BddAbove S
      · obtain ⟨m, hm⟩ := hB
        have hB_img : BddAbove ((fun x => c * x) '' S) :=
          ⟨c * m, by rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hm hx) hc_pos.le⟩
        refine le_antisymm ?_ ?_
        · refine csSup_le (hS.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          exact mul_le_mul_of_nonneg_left (le_csSup ⟨m, hm⟩ hx) hc_pos.le
        · rw [mul_comm c (sSup S), ← le_div_iff₀ hc_pos]
          refine csSup_le hS fun x hx => (le_div_iff₀ hc_pos).mpr ?_
          rw [mul_comm x c]
          exact le_csSup hB_img ⟨x, hx, rfl⟩
      · have hB_img : ¬ BddAbove ((fun x => c * x) '' S) := by
          rintro ⟨m, hm⟩
          apply hB
          refine ⟨m / c, fun x hx => (le_div_iff₀ hc_pos).mpr ?_⟩
          rw [mul_comm x c]
          exact hm ⟨x, hx, rfl⟩
        rw [Real.sSup_of_not_bddAbove hB_img, Real.sSup_of_not_bddAbove hB, mul_zero]

lemma erode_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    erode r a w (fun z => c * f z) y = c * erode r a w f y := by
  unfold erode
  have himg : (fun s : ℝ => Real.exp (r * |s|) * (c * f (y + s • w))) '' Set.Icc (-a) a =
      (fun x => c * x) '' ((fun s : ℝ => Real.exp (r * |s|) * f (y + s • w)) '' Set.Icc (-a) a) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp (r * |s|) * f (y + s • w), ⟨s, hs, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, by ring⟩
  rw [himg, real_sInf_mul_nonneg hc]

lemma erodePlus_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    erodePlus r a w (fun z => c * f z) y = c * erodePlus r a w f y := by
  unfold erodePlus
  have himg : (fun s : ℝ => Real.exp (r * s) * (c * f (y + s • w))) '' Set.Icc 0 a =
      (fun x => c * x) '' ((fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp (r * s) * f (y + s • w), ⟨s, hs, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, by ring⟩
  rw [himg, real_sInf_mul_nonneg hc]

lemma dilate_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    dilate r a w (fun z => c * f z) y = c * dilate r a w f y := by
  unfold dilate
  have himg : (fun s : ℝ => Real.exp (-r * |s|) * (c * f (y + s • w))) '' Set.Icc (-a) a =
      (fun x => c * x) '' ((fun s : ℝ => Real.exp (-r * |s|) * f (y + s • w)) '' Set.Icc (-a) a) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp (-r * |s|) * f (y + s • w), ⟨s, hs, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, by ring⟩
  rw [himg, real_sSup_mul_nonneg hc]

lemma dilatePlus_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    dilatePlus r a w (fun z => c * f z) y = c * dilatePlus r a w f y := by
  unfold dilatePlus
  have himg : (fun s : ℝ => Real.exp (-r * s) * (c * f (y + s • w))) '' Set.Icc 0 a =
      (fun x => c * x) '' ((fun s : ℝ => Real.exp (-r * s) * f (y + s • w)) '' Set.Icc 0 a) := by
    ext v
    simp only [Set.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Real.exp (-r * s) * f (y + s • w), ⟨s, hs, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s, hs, by ring⟩
  rw [himg, real_sSup_mul_nonneg hc]

lemma erode_translate {d : ℕ} (v : Fin d → ℝ) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    erode r a w (fun z => f (z + v)) y = erode r a w f (y + v) := by
  unfold erode
  simp only [add_right_comm y _ v]

lemma erodePlus_translate {d : ℕ} (v : Fin d → ℝ) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    erodePlus r a w (fun z => f (z + v)) y = erodePlus r a w f (y + v) := by
  unfold erodePlus
  simp only [add_right_comm y _ v]

lemma dilate_translate {d : ℕ} (v : Fin d → ℝ) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    dilate r a w (fun z => f (z + v)) y = dilate r a w f (y + v) := by
  unfold dilate
  simp only [add_right_comm y _ v]

lemma dilatePlus_translate {d : ℕ} (v : Fin d → ℝ) (r a : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    dilatePlus r a w (fun z => f (z + v)) y = dilatePlus r a w f (y + v) := by
  unfold dilatePlus
  simp only [add_right_comm y _ v]

lemma erodePlus_eq_min {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    erodePlus r a w f y = min (f y) (Real.exp (r * a) * f (y + a • w)) := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow ((fun s : ℝ => Real.exp (r * s) * f (y + s • w)) '' Set.Icc 0 a) :=
      ⟨0, by
        rintro _ ⟨s, hs, rfl⟩
        exact mul_nonneg (zero_le_one.trans (Real.one_le_exp (mul_nonneg hr hs.1)))
          (admissible_nonneg hf _)⟩
    refine le_min ?_ ?_
    · exact csInf_le hbdd ⟨0, ⟨le_rfl, ha⟩, by simp⟩
    · exact csInf_le hbdd ⟨a, ⟨ha, le_rfl⟩, rfl⟩
  · refine le_csInf ((Set.nonempty_Icc.mpr ha).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    let g : ℝ → ℝ := fun u => Real.exp (r * u) * f (y + u • w)
    have hg_lc : LogConcave g := by
      have h1 : LogConcave (fun u : ℝ => Real.exp (r * u)) := by
        simpa only [add_zero] using logConcave_exp_affine r 0
      exact logConcave_mul h1 (logConcave_comp_ray y w hf.logConcave)
    have hg_on : LogConcaveOn Set.univ g := logConcave_iff_univ.mp hg_lc
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0]
      exact min_le_right _ _
    · let t : ℝ := s / a
      have ht0 : 0 ≤ t := div_nonneg hs.1 ha
      have ht1 : t ≤ 1 := (div_le_one ha_pos).mpr hs.2
      have hcomb : (1 - t) • (0 : ℝ) + t • a = s := by
        simp only [smul_eq_mul, mul_zero, zero_add, t]
        exact div_mul_cancel₀ s ha_pos.ne'
      have hq := logConcaveOn_quasiconcave hg_on (Set.mem_univ (0 : ℝ)) (Set.mem_univ a) ht0 ht1
      rw [hcomb] at hq
      simpa [g] using hq

private lemma erode_comm_le {d : ℕ} {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    erode r₁ a w (erode r₂ b w f) y ≤ erode r₂ b w (erode r₁ a w f) y := by
  have hcont₁ : Continuous (erode r₁ a w f) := continuous_erode ha w hf_cont
  obtain ⟨t, ht, hRHS⟩ := erode_exists_mem hb w hcont₁ y
  obtain ⟨s, hs, hinner⟩ := erode_exists_mem ha w hf_cont (y + t • w)
  have hbdd₁ : BddBelow
      ((fun u : ℝ => Real.exp (r₁ * |u|) * erode r₂ b w f (y + u • w)) '' Set.Icc (-a) a) :=
    ⟨0, by rintro _ ⟨u, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (erode_nonneg hf_nn _)⟩
  have hbdd₂ : BddBelow
      ((fun v : ℝ => Real.exp (r₂ * |v|) * f ((y + s • w) + v • w)) '' Set.Icc (-b) b) :=
    ⟨0, by rintro _ ⟨v, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
  have hle₁ : erode r₁ a w (erode r₂ b w f) y ≤ Real.exp (r₁ * |s|) * erode r₂ b w f (y + s • w) :=
    csInf_le hbdd₁ ⟨s, hs, rfl⟩
  have hle₂ : erode r₂ b w f (y + s • w) ≤ Real.exp (r₂ * |t|) * f ((y + s • w) + t • w) :=
    csInf_le hbdd₂ ⟨t, ht, rfl⟩
  calc
    erode r₁ a w (erode r₂ b w f) y
      ≤ Real.exp (r₁ * |s|) * erode r₂ b w f (y + s • w) := hle₁
    _ ≤ Real.exp (r₁ * |s|) * (Real.exp (r₂ * |t|) * f ((y + s • w) + t • w)) :=
        mul_le_mul_of_nonneg_left hle₂ (Real.exp_nonneg _)
    _ = Real.exp (r₂ * |t|) * (Real.exp (r₁ * |s|) * f ((y + t • w) + s • w)) := by
        rw [add_right_comm y (s • w) (t • w), mul_left_comm]
    _ = erode r₂ b w (erode r₁ a w f) y := by rw [← hinner, ← hRHS]

lemma erode_comm {d : ℕ} {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    erode r₁ a w (erode r₂ b w f) y = erode r₂ b w (erode r₁ a w f) y :=
  le_antisymm (erode_comm_le ha hb w hf_cont hf_nn y) (erode_comm_le hb ha w hf_cont hf_nn y)

lemma erode_add {d : ℕ} {r a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    erode r a w (erode r b w f) y = erode r (a + b) w f y := by
  rcases (add_nonneg ha hb).eq_or_lt with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp only [ha0, hb0, add_zero, erode_zero_radius]
  · have hcont_b : Continuous (erode r b w f) := continuous_erode hb w hf_cont
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu, hRHS⟩ := erode_exists_mem (add_nonneg ha hb) w hf_cont y
      have hbdd_a : BddBelow
          ((fun s : ℝ => Real.exp (r * |s|) * erode r b w f (y + s • w)) '' Set.Icc (-a) a) :=
        ⟨0, by rintro _ ⟨s, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (erode_nonneg hf_nn _)⟩
      let s : ℝ := (a / (a + b)) * u
      let t : ℝ := (b / (a + b)) * u
      have hsa : 0 ≤ a / (a + b) := div_nonneg ha hab_pos.le
      have htb : 0 ≤ b / (a + b) := div_nonneg hb hab_pos.le
      have hs : s ∈ Set.Icc (-a) a := by
        constructor
        · calc
            -a = (a / (a + b)) * (-(a + b)) := by
                rw [mul_neg, div_mul_cancel₀ _ hab_pos.ne']
            _ ≤ (a / (a + b)) * u := mul_le_mul_of_nonneg_left hu.1 hsa
        · calc
            (a / (a + b)) * u ≤ (a / (a + b)) * (a + b) := mul_le_mul_of_nonneg_left hu.2 hsa
            _ = a := div_mul_cancel₀ _ hab_pos.ne'
      have ht : t ∈ Set.Icc (-b) b := by
        constructor
        · calc
            -b = (b / (a + b)) * (-(a + b)) := by
                rw [mul_neg, div_mul_cancel₀ _ hab_pos.ne']
            _ ≤ (b / (a + b)) * u := mul_le_mul_of_nonneg_left hu.1 htb
        · calc
            (b / (a + b)) * u ≤ (b / (a + b)) * (a + b) := mul_le_mul_of_nonneg_left hu.2 htb
            _ = b := div_mul_cancel₀ _ hab_pos.ne'
      have hst_sum : s + t = u := by
        dsimp only [s, t]
        rw [← add_mul, ← add_div, div_self hab_pos.ne', one_mul]
      have hst_abs : |s| + |t| = |u| := by
        dsimp only [s, t]
        rw [abs_mul, abs_mul, abs_of_nonneg hsa, abs_of_nonneg htb,
          ← add_mul, ← add_div, div_self hab_pos.ne', one_mul]
      have hbdd_b : BddBelow
          ((fun v : ℝ => Real.exp (r * |v|) * f ((y + s • w) + v • w)) '' Set.Icc (-b) b) :=
        ⟨0, by rintro _ ⟨v, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
      have hle₁ : erode r a w (erode r b w f) y ≤ Real.exp (r * |s|) * erode r b w f (y + s • w) :=
        csInf_le hbdd_a ⟨s, hs, rfl⟩
      have hle₂ : erode r b w f (y + s • w) ≤ Real.exp (r * |t|) * f ((y + s • w) + t • w) :=
        csInf_le hbdd_b ⟨t, ht, rfl⟩
      calc
        erode r a w (erode r b w f) y
          ≤ Real.exp (r * |s|) * erode r b w f (y + s • w) := hle₁
        _ ≤ Real.exp (r * |s|) * (Real.exp (r * |t|) * f ((y + s • w) + t • w)) :=
            mul_le_mul_of_nonneg_left hle₂ (Real.exp_nonneg _)
        _ = Real.exp (r * (|s| + |t|)) * f (y + (s + t) • w) := by
            rw [← mul_assoc, ← Real.exp_add, ← mul_add, add_assoc, ← add_smul]
        _ = Real.exp (r * |u|) * f (y + u • w) := by rw [hst_abs, hst_sum]
        _ = erode r (a + b) w f y := hRHS.symm
    · obtain ⟨s, hs, hLHS⟩ := erode_exists_mem ha w hcont_b y
      obtain ⟨t, ht, hinner⟩ := erode_exists_mem hb w hf_cont (y + s • w)
      have hbdd_ab : BddBelow
          ((fun u : ℝ => Real.exp (r * |u|) * f (y + u • w)) '' Set.Icc (-(a + b)) (a + b)) :=
        ⟨0, by rintro _ ⟨u, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
      have hst : s + t ∈ Set.Icc (-(a + b)) (a + b) :=
        ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      have hle_ab : erode r (a + b) w f y ≤ Real.exp (r * |s + t|) * f (y + (s + t) • w) :=
        csInf_le hbdd_ab ⟨s + t, hst, rfl⟩
      have hexp_le : Real.exp (r * |s + t|) ≤ Real.exp (r * (|s| + |t|)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_add_le s t) hr)
      calc
        erode r (a + b) w f y
          ≤ Real.exp (r * |s + t|) * f (y + (s + t) • w) := hle_ab
        _ ≤ Real.exp (r * (|s| + |t|)) * f (y + (s + t) • w) :=
            mul_le_mul_of_nonneg_right hexp_le (hf_nn _)
        _ = Real.exp (r * |s|) * (Real.exp (r * |t|) * f ((y + s • w) + t • w)) := by
            rw [mul_add, Real.exp_add, mul_assoc, add_assoc, ← add_smul]
        _ = erode r a w (erode r b w f) y := by rw [← hinner, ← hLHS]

lemma erode_eq_erodePlus_comp {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    erode r a w f y = erodePlus r a (-w) (erodePlus r a w f) y := by
  have hcont_p : Continuous (erodePlus r a w f) := continuous_erodePlus ha w hf_cont
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hRHS⟩ := erodePlus_exists_mem ha (-w) hcont_p y
    obtain ⟨t, ht, hinner⟩ := erodePlus_exists_mem ha w hf_cont (y + s • (-w))
    have hbdd : BddBelow ((fun u : ℝ => Real.exp (r * |u|) * f (y + u • w)) '' Set.Icc (-a) a) :=
      ⟨0, by rintro _ ⟨u, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
    have hts : t - s ∈ Set.Icc (-a) a :=
      ⟨by linarith [hs.1, hs.2, ht.1, ht.2], by linarith [hs.1, hs.2, ht.1, ht.2]⟩
    have habs : |t - s| ≤ s + t :=
      abs_le.mpr ⟨by linarith [hs.1, ht.1], by linarith [hs.1, ht.1]⟩
    have hexp_le : Real.exp (r * |t - s|) ≤ Real.exp (r * (s + t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hr)
    have harg : y + (t - s) • w = (y + s • (-w)) + t • w := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    calc
      erode r a w f y
        ≤ Real.exp (r * |t - s|) * f (y + (t - s) • w) := csInf_le hbdd ⟨t - s, hts, rfl⟩
      _ ≤ Real.exp (r * (s + t)) * f (y + (t - s) • w) :=
          mul_le_mul_of_nonneg_right hexp_le (hf_nn _)
      _ = Real.exp (r * s) * (Real.exp (r * t) * f ((y + s • (-w)) + t • w)) := by
          rw [mul_add, Real.exp_add, mul_assoc, harg]
      _ = erodePlus r a (-w) (erodePlus r a w f) y := by rw [← hinner, ← hRHS]
  · obtain ⟨u, hu, hLHS⟩ := erode_exists_mem ha w hf_cont y
    let s : ℝ := if 0 ≤ u then 0 else -u
    let t : ℝ := if 0 ≤ u then u else 0
    have hs : s ∈ Set.Icc 0 a := by
      dsimp only [s]
      split_ifs with hu0
      · exact ⟨le_rfl, ha⟩
      · exact ⟨by linarith, by linarith [hu.1]⟩
    have ht : t ∈ Set.Icc 0 a := by
      dsimp only [t]
      split_ifs with hu0
      · exact ⟨hu0, hu.2⟩
      · exact ⟨le_rfl, ha⟩
    have hts_eq : t - s = u := by
      dsimp only [s, t]
      split_ifs <;> ring
    have hst_abs : s + t = |u| := by
      dsimp only [s, t]
      split_ifs with hu0
      · rw [zero_add, abs_of_nonneg hu0]
      · rw [add_zero, abs_of_neg (lt_of_not_ge hu0)]
    have harg : (y + s • (-w)) + t • w = y + u • w := by
      rw [← hts_eq]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hbdd₁ : BddBelow
        ((fun v : ℝ => Real.exp (r * v) * erodePlus r a w f (y + v • (-w))) '' Set.Icc 0 a) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (erodePlus_nonneg hf_nn _)⟩
    have hbdd₂ : BddBelow
        ((fun v : ℝ => Real.exp (r * v) * f ((y + s • (-w)) + v • w)) '' Set.Icc 0 a) :=
      ⟨0, by rintro _ ⟨v, _, rfl⟩; exact mul_nonneg (Real.exp_nonneg _) (hf_nn _)⟩
    have hle₁ : erodePlus r a (-w) (erodePlus r a w f) y ≤
        Real.exp (r * s) * erodePlus r a w f (y + s • (-w)) :=
      csInf_le hbdd₁ ⟨s, hs, rfl⟩
    have hle₂ : erodePlus r a w f (y + s • (-w)) ≤
        Real.exp (r * t) * f ((y + s • (-w)) + t • w) :=
      csInf_le hbdd₂ ⟨t, ht, rfl⟩
    calc
      erodePlus r a (-w) (erodePlus r a w f) y
        ≤ Real.exp (r * s) * erodePlus r a w f (y + s • (-w)) := hle₁
      _ ≤ Real.exp (r * s) * (Real.exp (r * t) * f ((y + s • (-w)) + t • w)) :=
          mul_le_mul_of_nonneg_left hle₂ (Real.exp_nonneg _)
      _ = Real.exp (r * (s + t)) * f (y + u • w) := by
          rw [← mul_assoc, ← Real.exp_add, ← mul_add, harg]
      _ = Real.exp (r * |u|) * f (y + u • w) := by rw [hst_abs]
      _ = erode r a w f y := hLHS.symm

private lemma dilatePlus_sub_le {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    dilatePlus r a w f y - dilatePlus r a w g y ≤ ε := by
  obtain ⟨s, hs, hfx⟩ := dilatePlus_exists_mem ha w hf y
  have hψ : Continuous (fun v : ℝ => Real.exp (-r * v) * g (y + v • w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun v : ℝ => Real.exp (-r * v) * g (y + v • w)) '' Set.Icc 0 a) :=
    (isCompact_Icc.image hψ).bddAbove
  have hgx : Real.exp (-r * s) * g (y + s • w) ≤ dilatePlus r a w g y :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hexp_le : Real.exp (-r * s) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hr hs.1))
  have hdiff : Real.exp (-r * s) * f (y + s • w) - Real.exp (-r * s) * g (y + s • w) ≤ ε := by
    calc
      Real.exp (-r * s) * f (y + s • w) - Real.exp (-r * s) * g (y + s • w)
        = Real.exp (-r * s) * (f (y + s • w) - g (y + s • w)) := by ring
      _ ≤ Real.exp (-r * s) * |f (y + s • w) - g (y + s • w)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ 1 * ε := mul_le_mul hexp_le (hε _) (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  linarith

lemma dilatePlus_dist_le {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    |dilatePlus r a w f y - dilatePlus r a w g y| ≤ ε := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hε' : ∀ z, |g z - f z| ≤ ε := fun z => by rw [abs_sub_comm]; exact hε z
    linarith [dilatePlus_sub_le hr ha w hg hf hε' y]
  · exact dilatePlus_sub_le hr ha w hf hg hε y

private lemma erode_sub_le {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    erode r a w f y - erode r a w g y ≤ Real.exp (r * a) * ε := by
  obtain ⟨s, hs, hgx⟩ := erode_exists_mem ha w hg y
  have hψ : Continuous (fun v : ℝ => Real.exp (r * |v|) * f (y + v • w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).mul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddBelow ((fun v : ℝ => Real.exp (r * |v|) * f (y + v • w)) '' Set.Icc (-a) a) :=
    (isCompact_Icc.image hψ).bddBelow
  have hfx : erode r a w f y ≤ Real.exp (r * |s|) * f (y + s • w) :=
    csInf_le hbdd ⟨s, hs, rfl⟩
  have hexp_le : Real.exp (r * |s|) ≤ Real.exp (r * a) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hs.1, hs.2⟩) hr)
  have hdiff : Real.exp (r * |s|) * f (y + s • w) - Real.exp (r * |s|) * g (y + s • w) ≤
      Real.exp (r * a) * ε := by
    calc
      Real.exp (r * |s|) * f (y + s • w) - Real.exp (r * |s|) * g (y + s • w)
        = Real.exp (r * |s|) * (f (y + s • w) - g (y + s • w)) := by ring
      _ ≤ Real.exp (r * |s|) * |f (y + s • w) - g (y + s • w)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ Real.exp (r * a) * ε :=
          mul_le_mul hexp_le (hε _) (abs_nonneg _) (Real.exp_nonneg _)
  linarith

lemma erode_dist_le {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    |erode r a w f y - erode r a w g y| ≤ Real.exp (r * a) * ε := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hε' : ∀ z, |g z - f z| ≤ ε := fun z => by rw [abs_sub_comm]; exact hε z
    linarith [erode_sub_le hr ha w hg hf hε' y]
  · exact erode_sub_le hr ha w hf hg hε y

lemma erodePlus_tendstoUniformly {d : ℕ} {r : ℝ} (hr : 0 ≤ r) (w : Fin d → ℝ)
    {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ} {a : ℕ → ℝ}
    (ha_nn : ∀ k, 0 ≤ a k) (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0))
    (hg_adm : ∀ k, Admissible (g k)) (hf_adm : Admissible f)
    (hunif : TendstoUniformly g f Filter.atTop) :
    TendstoUniformly (fun k y => erodePlus r (a k) w (g k) y) f Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ z, |f z| ≤ M := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨z₀, _, hz₀⟩ :=
        hf_adm.hasCompactSupport.isCompact.exists_isMaxOn hne hf_adm.continuous.abs.continuousOn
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
  have huc : UniformContinuous f :=
    hf_adm.hasCompactSupport.uniformContinuous_of_continuous hf_adm.continuous
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp huc (ε / 4) (by linarith)
  have hlim_exp : Filter.Tendsto (fun k => Real.exp (r * a k)) Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto (fun k => r * a k) Filter.atTop (nhds (r * 0)) :=
      tendsto_const_nhds.mul ha_lim
    rw [mul_zero] at hmul
    have hexp : Filter.Tendsto (fun k => Real.exp (r * a k)) Filter.atTop (nhds (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hmul
    rwa [Real.exp_zero] at hexp
  have hev_exp_le : ∀ᶠ k in Filter.atTop, Real.exp (r * a k) ≤ 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hlim_exp 1 zero_lt_one] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    linarith
  have hev_exp_diff : ∀ᶠ k in Filter.atTop, |Real.exp (r * a k) - 1| < ε / (4 * M) := by
    have hpos : 0 < ε / (4 * M) := by positivity
    filter_upwards [Metric.tendsto_nhds.mp hlim_exp (ε / (4 * M)) hpos] with k hk
    rwa [Real.dist_eq] at hk
  have hev_shift : ∀ᶠ k in Filter.atTop, dist (a k • w) 0 < δ := by
    have hlim_smul : Filter.Tendsto (fun k => a k • w) Filter.atTop (nhds ((0 : ℝ) • w)) :=
      ha_lim.smul tendsto_const_nhds
    rw [zero_smul] at hlim_smul
    exact Metric.tendsto_nhds.mp hlim_smul δ hδ
  have hev_unif : ∀ᶠ k in Filter.atTop, ∀ z, dist (f z) (g k z) < ε / 8 :=
    (Metric.tendstoUniformly_iff.mp hunif) (ε / 8) (by linarith)
  filter_upwards [hev_exp_le, hev_exp_diff, hev_shift, hev_unif] with
    k hk_exp hk_diff hk_shift hk_unif y
  rw [erodePlus_eq_min hr (ha_nn k) w (hg_adm k) y]
  have h1 : |g k y - f y| < ε := by
    have h := hk_unif y
    rw [Real.dist_eq, abs_sub_comm] at h
    linarith
  have h2 : |Real.exp (r * a k) * g k (y + a k • w) - f y| < ε := by
    have hu1 : |g k (y + a k • w) - f (y + a k • w)| < ε / 8 := by
      have h := hk_unif (y + a k • w)
      rwa [Real.dist_eq, abs_sub_comm] at h
    have hu2 : |f (y + a k • w) - f y| < ε / 4 := by
      have hdist : dist (y + a k • w) y < δ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        rwa [dist_eq_norm, sub_zero] at hk_shift
      have h := hδ_spec hdist
      rwa [Real.dist_eq] at h
    have hterm1 : Real.exp (r * a k) * |g k (y + a k • w) - f (y + a k • w)| < ε / 4 := by
      have hpos_exp : 0 < Real.exp (r * a k) := Real.exp_pos _
      calc
        Real.exp (r * a k) * |g k (y + a k • w) - f (y + a k • w)|
          < Real.exp (r * a k) * (ε / 8) := mul_lt_mul_of_pos_left hu1 hpos_exp
        _ ≤ 2 * (ε / 8) := mul_le_mul_of_nonneg_right hk_exp (by linarith)
        _ = ε / 4 := by ring
    have hterm2 : |Real.exp (r * a k) - 1| * |f (y + a k • w)| < ε / 4 := by
      calc
        |Real.exp (r * a k) - 1| * |f (y + a k • w)|
          ≤ |Real.exp (r * a k) - 1| * M := mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
        _ < (ε / (4 * M)) * M := mul_lt_mul_of_pos_right hk_diff hM_pos
        _ = ε / 4 := by rw [← div_div, div_mul_cancel₀ _ hM_pos.ne']
    have htri : |Real.exp (r * a k) * g k (y + a k • w) - f y| ≤
        Real.exp (r * a k) * |g k (y + a k • w) - f (y + a k • w)| +
          |Real.exp (r * a k) - 1| * |f (y + a k • w)| +
          |f (y + a k • w) - f y| := by
      have heq : Real.exp (r * a k) * g k (y + a k • w) - f y =
          Real.exp (r * a k) * (g k (y + a k • w) - f (y + a k • w)) +
            (Real.exp (r * a k) - 1) * f (y + a k • w) +
            (f (y + a k • w) - f y) := by ring
      rw [heq]
      calc
        |Real.exp (r * a k) * (g k (y + a k • w) - f (y + a k • w)) +
              (Real.exp (r * a k) - 1) * f (y + a k • w) +
              (f (y + a k • w) - f y)|
          ≤ |Real.exp (r * a k) * (g k (y + a k • w) - f (y + a k • w)) +
              (Real.exp (r * a k) - 1) * f (y + a k • w)| + |f (y + a k • w) - f y| :=
            abs_add_le _ _
        _ ≤ |Real.exp (r * a k) * (g k (y + a k • w) - f (y + a k • w))| +
              |(Real.exp (r * a k) - 1) * f (y + a k • w)| + |f (y + a k • w) - f y| := by
            linarith [abs_add_le (Real.exp (r * a k) * (g k (y + a k • w) - f (y + a k • w)))
              ((Real.exp (r * a k) - 1) * f (y + a k • w))]
        _ = Real.exp (r * a k) * |g k (y + a k • w) - f (y + a k • w)| +
              |Real.exp (r * a k) - 1| * |f (y + a k • w)| + |f (y + a k • w) - f y| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  rcases le_total (g k y) (Real.exp (r * a k) * g k (y + a k • w)) with hmin | hmin
  · rwa [min_eq_left hmin]
  · rwa [min_eq_right hmin]

end KomlosConjecture.Analysis.Operators

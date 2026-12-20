import Main.Analysis.LogConcave
import Main.Analysis.Admissible
import Main.Analysis.Unimodal
import Main.Analysis.Operators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.Support
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Analysis.Variation

open MeasureTheory
open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Analysis.Unimodal
open KomlosConjecture.Analysis.Operators

noncomputable def forwardDiff {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (h : ℝ) : ℝ :=
  ∫ y : Fin d → ℝ, max (Real.exp (-r * h) * f (y + h • w) - f y) 0

noncomputable def expQuot (r a : ℝ) : ℝ := (1 - Real.exp (-r * a)) / r

noncomputable def oneSidedVar {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  (mass (dilatePlus r 1 w f) - mass f) / expQuot r 1

noncomputable def symmVar {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  oneSidedVar r w f + oneSidedVar r (-w) f

noncomputable def gridDilate {d : ℕ} (r : ℝ) (w : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ)
    (h : ℝ) (N : ℕ) (y : Fin d → ℝ) : ℝ :=
  (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun k => Real.exp (-r * ((k : ℝ) * h)) * f (y + ((k : ℝ) * h) • w))

lemma expQuot_pos {r a : ℝ} (hr : 0 < r) (ha : 0 < a) : 0 < expQuot r a := by
  unfold expQuot
  have hlt : Real.exp (-r * a) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact div_pos (sub_pos.mpr hlt) hr

lemma expQuot_zero_right (r : ℝ) : expQuot r 0 = 0 := by
  unfold expQuot
  rw [mul_zero, Real.exp_zero, sub_self, zero_div]

lemma expQuot_div_tendsto_one {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun h : ℝ => expQuot r h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1 : HasDerivAt (fun h : ℝ => -r * h) (-r) 0 := hasDerivAt_const_mul (-r)
  have h2 : HasDerivAt (fun h : ℝ => Real.exp (-r * h)) (-r) 0 := by
    simpa only [mul_zero, Real.exp_zero, one_mul] using h1.exp
  have h3 : HasDerivAt (fun h : ℝ => 1 - Real.exp (-r * h)) r 0 := by
    simpa only [neg_neg] using h2.const_sub (1 : ℝ)
  have h4 : HasDerivAt (expQuot r) 1 0 := by
    have hdiv := h3.div_const r
    rw [div_self hr.ne'] at hdiv
    exact hdiv
  refine h4.tendsto_slope_zero_right.congr fun h => ?_
  rw [zero_add, expQuot_zero_right, sub_zero, smul_eq_mul, div_eq_inv_mul]

lemma geom_sum_exp (r h : ℝ) (hr : 0 < r) (hh : 0 < h) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, Real.exp (-r * (((k - 1 : ℕ) : ℝ) * h)) =
      expQuot r ((N : ℝ) * h) / expQuot r h := by
  induction N with
  | zero =>
      have h_empty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      rw [h_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, expQuot_zero_right, zero_div]
  | succ N ih =>
      have h_ins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      rw [h_ins, Finset.sum_insert h_not_mem, ih]
      simp only [Nat.add_sub_cancel]
      have h1_lt : Real.exp (-r * h) < 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      have h1_ne : 1 - Real.exp (-r * h) ≠ 0 := by linarith
      have h_exp : Real.exp (-r * (((N + 1 : ℕ) : ℝ) * h)) =
          Real.exp (-r * ((N : ℝ) * h)) * Real.exp (-r * h) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      unfold expQuot
      rw [div_div_div_cancel_right₀ hr.ne', div_div_div_cancel_right₀ hr.ne', h_exp]
      rw [eq_div_iff h1_ne, add_mul, div_mul_cancel₀ _ h1_ne]
      ring

private lemma mul_max_zero {c x : ℝ} (hc : 0 ≤ c) : max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with hx | hx
  · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx
    rw [max_eq_right hcx, max_eq_right hx, mul_zero]
  · have hcx : 0 ≤ c * x := mul_nonneg hc hx
    rw [max_eq_left hcx, max_eq_left hx]

private lemma continuous_sum_Icc {d : ℕ} (T : ℕ → (Fin d → ℝ) → ℝ)
    (hT : ∀ k, Continuous (T k)) :
    ∀ N : ℕ, Continuous (fun y => ∑ k ∈ Finset.Icc 1 N, T k y)
  | 0 => by
      have h_empty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      simpa only [h_empty, Finset.sum_empty] using continuous_const
  | N + 1 => by
      have h_ins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      have heq : (fun y => ∑ k ∈ Finset.Icc 1 (N + 1), T k y) =
          fun y => T (N + 1) y + ∑ k ∈ Finset.Icc 1 N, T k y := by
        ext y
        rw [h_ins, Finset.sum_insert h_not_mem]
      rw [heq]
      exact (hT (N + 1)).add (continuous_sum_Icc T hT N)

private lemma integrable_sum_Icc {d : ℕ} (T : ℕ → (Fin d → ℝ) → ℝ)
    (hT : ∀ k, Integrable (T k)) :
    ∀ N : ℕ, Integrable (fun y => ∑ k ∈ Finset.Icc 1 N, T k y)
  | 0 => by
      have h_empty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      simpa only [h_empty, Finset.sum_empty] using admissible_integrable (admissible_zero d)
  | N + 1 => by
      have h_ins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      have heq : (fun y => ∑ k ∈ Finset.Icc 1 (N + 1), T k y) =
          fun y => T (N + 1) y + ∑ k ∈ Finset.Icc 1 N, T k y := by
        ext y
        rw [h_ins, Finset.sum_insert h_not_mem]
      rw [heq]
      exact (hT (N + 1)).add (integrable_sum_Icc T hT N)

private lemma integral_sum_Icc {d : ℕ} (T : ℕ → (Fin d → ℝ) → ℝ)
    (hT : ∀ k, Integrable (T k)) :
    ∀ N : ℕ, (∫ y : Fin d → ℝ, ∑ k ∈ Finset.Icc 1 N, T k y) =
      ∑ k ∈ Finset.Icc 1 N, ∫ y : Fin d → ℝ, T k y
  | 0 => by
      have h_empty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      simp only [h_empty, Finset.sum_empty, integral_zero]
  | N + 1 => by
      have h_ins : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : N + 1 ∉ Finset.Icc 1 N := by
        simp only [Finset.mem_Icc]
        omega
      have heq : (fun y => ∑ k ∈ Finset.Icc 1 (N + 1), T k y) =
          fun y => T (N + 1) y + ∑ k ∈ Finset.Icc 1 N, T k y := by
        ext y
        rw [h_ins, Finset.sum_insert h_not_mem]
      rw [heq, integral_add (hT (N + 1)) (integrable_sum_Icc T hT N),
        integral_sum_Icc T hT N, h_ins, Finset.sum_insert h_not_mem]

private lemma gridDilate_telescope {d : ℕ} (r : ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    gridDilate r w f h N y - f y =
      ∑ k ∈ Finset.Icc 1 N,
        Real.exp (-r * (((k - 1 : ℕ) : ℝ) * h)) *
          max (Real.exp (-r * h) * f ((y + (((k - 1 : ℕ) : ℝ) * h) • w) + h • w) -
            f (y + (((k - 1 : ℕ) : ℝ) * h) • w)) 0 := by
  let g : ℝ → ℝ := fun s => Real.exp (-r * s) * f (y + s • w)
  have hg_exp : LogConcave (fun s : ℝ => Real.exp (-r * s)) := by
    simpa only [add_zero] using logConcave_exp_affine (-r) 0
  have hg_lc : LogConcave g := logConcave_mul hg_exp (logConcave_comp_ray y w hf.logConcave)
  have hg_on : LogConcaveOn Set.univ g := logConcave_iff_univ.mp hg_lc
  let a : ℕ → ℝ := fun k => (k : ℝ) * h
  have ha_mem : ∀ k ≤ N, a k ∈ Set.univ := fun _ _ => Set.mem_univ _
  have ha_mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j := fun i j hij _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hh
  have hqc : QuasiconcaveOnFin N (fun k => g (a k)) :=
    logConcaveOn_quasiconcaveOnFin convex_univ hg_on ha_mem ha_mono
  have huni : UnimodalOnFin N (fun k => g (a k)) := quasiconcaveOnFin_imp_unimodal hqc
  have htel := unimodal_telescope huni
  have h0 : g (a 0) = f y := by simp [g, a]
  change gridDilate r w f h N y - g (a 0) =
    ∑ k ∈ Finset.Icc 1 N, max (g (a k) - g (a (k - 1))) 0 at htel
  rw [h0] at htel
  rw [htel]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  let s : ℝ := ((k - 1 : ℕ) : ℝ) * h
  have hak : a k = s + h := by
    dsimp only [a, s]
    have hcast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
      rw [show (k : ℝ) = (((k - 1) + 1 : ℕ) : ℝ) from congrArg Nat.cast (Nat.sub_add_cancel hk1).symm,
        Nat.cast_add, Nat.cast_one]
    rw [hcast]
    ring
  have hsub : g (a k) - g (a (k - 1)) =
      Real.exp (-r * s) * (Real.exp (-r * h) * f ((y + s • w) + h • w) - f (y + s • w)) := by
    dsimp only [g]
    rw [hak, show a (k - 1) = s by rfl]
    rw [mul_add (-r) s h, Real.exp_add, add_smul s h w, ← add_assoc y (s • w) (h • w)]
    ring
  rw [hsub, mul_max_zero (Real.exp_nonneg _)]

private lemma gridDilate_continuous {d : ℕ} (r : ℝ) {h : ℝ} (hh : 0 ≤ h) (N : ℕ)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Continuous (gridDilate r w f h N) := by
  let T : ℕ → (Fin d → ℝ) → ℝ := fun k y =>
    Real.exp (-r * (((k - 1 : ℕ) : ℝ) * h)) *
      max (Real.exp (-r * h) * f ((y + (((k - 1 : ℕ) : ℝ) * h) • w) + h • w) -
        f (y + (((k - 1 : ℕ) : ℝ) * h) • w)) 0
  have hT : ∀ k, Continuous (T k) := fun k =>
    continuous_const.mul
      (((continuous_const.mul (hf.continuous.comp
        ((continuous_id.add continuous_const).add continuous_const))).sub
        (hf.continuous.comp (continuous_id.add continuous_const))).max continuous_const)
  have heq : gridDilate r w f h N = fun y => f y + ∑ k ∈ Finset.Icc 1 N, T k y := by
    ext y
    rw [add_comm (f y)]
    exact eq_add_of_sub_eq (gridDilate_telescope r hh N w hf y)
  rw [heq]
  exact hf.continuous.add (continuous_sum_Icc T hT N)

private lemma gridDilate_eq_zero_of_compl {d : ℕ} (r : ℝ) {h A : ℝ} (hh : 0 ≤ h) (hA : 0 ≤ A)
    (w : Fin d → ℝ) {N : ℕ} (hNh : (N : ℝ) * h ≤ A)
    {f : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)} (hK : ∀ z ∉ K, f z = 0)
    {y : Fin d → ℝ}
    (hy : y ∉ Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-A) A)) :
    gridDilate r w f h N y = 0 := by
  have hzero : ∀ j ∈ Finset.range (N + 1),
      Real.exp (-r * ((j : ℝ) * h)) * f (y + ((j : ℝ) * h) • w) = 0 := by
    intro j hj
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hs_nn : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
    have hs_le : (j : ℝ) * h ≤ A :=
      le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) hh) hNh
    have hnot : y + ((j : ℝ) * h) • w ∉ K := by
      intro hmem
      apply hy
      refine Set.mem_image2.mpr ⟨y + ((j : ℝ) * h) • w, hmem, (-((j : ℝ) * h)) • w,
        ⟨(j : ℝ) * h, ⟨by linarith, hs_le⟩, rfl⟩, ?_⟩
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hK _ hnot, mul_zero]
  unfold gridDilate
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    exact (hzero j hj).le
  · have h0 : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
    simpa only [hzero 0 h0] using
      (Finset.range (N + 1)).le_sup'
        (fun j => Real.exp (-r * ((j : ℝ) * h)) * f (y + ((j : ℝ) * h) • w)) h0

set_option linter.unusedVariables false in
lemma gridDilate_mass_sub {d : ℕ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (gridDilate r w f h N) - mass f =
      (expQuot r ((N : ℝ) * h) / expQuot r h) * forwardDiff r w f h := by
  let Δf : (Fin d → ℝ) → ℝ := fun z => max (Real.exp (-r * h) * f (z + h • w) - f z) 0
  have hΔ_cont : Continuous Δf :=
    ((continuous_const.mul (hf.continuous.comp (continuous_id.add continuous_const))).sub
      hf.continuous).max continuous_const
  let K₀ : Set (Fin d → ℝ) :=
    Set.image2 (· + ·) (tsupport f) ((fun s : ℝ => (-s) • w) '' Set.Icc (-h) h)
  have hK₀ : IsCompact K₀ := isCompact_dilate_support h w hf.hasCompactSupport.isCompact
  have hΔ_zero : ∀ z ∉ K₀, Δf z = 0 := by
    intro z hz
    have hz1 : z ∉ tsupport f := by
      intro hmem
      apply hz
      exact Set.mem_image2.mpr ⟨z, hmem, (-0) • w, ⟨0, ⟨by linarith, hh.le⟩, rfl⟩, by simp⟩
    have hz2 : z + h • w ∉ tsupport f := by
      intro hmem
      apply hz
      refine Set.mem_image2.mpr
        ⟨z + h • w, hmem, (-h) • w, ⟨h, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have hf1 : f z = 0 := Function.notMem_support.mp fun hs => hz1 (subset_tsupport f hs)
    have hf2 : f (z + h • w) = 0 :=
      Function.notMem_support.mp fun hs => hz2 (subset_tsupport f hs)
    simp only [Δf, hf1, hf2, mul_zero, sub_zero, max_self]
  have hΔ_supp : HasCompactSupport Δf := HasCompactSupport.intro hK₀ hΔ_zero
  let c : ℕ → ℝ := fun k => Real.exp (-r * (((k - 1 : ℕ) : ℝ) * h))
  let v : ℕ → Fin d → ℝ := fun k => (((k - 1 : ℕ) : ℝ) * h) • w
  let T : ℕ → (Fin d → ℝ) → ℝ := fun k y => c k * Δf (y + v k)
  have hT_cont : ∀ k, Continuous (T k) := fun k =>
    continuous_const.mul (hΔ_cont.comp (continuous_id.add continuous_const))
  have hT_supp : ∀ k, HasCompactSupport (T k) := fun k => by
    have hshift : HasCompactSupport (fun y => Δf (y + v k)) := by
      simpa only [Function.comp_def, Homeomorph.coe_addRight] using
        hΔ_supp.comp_homeomorph (Homeomorph.addRight (v k))
    exact hshift.comp_left (g := fun x => c k * x) (mul_zero (c k))
  have hT_int : ∀ k, Integrable (T k) := fun k =>
    (hT_cont k).integrable_of_hasCompactSupport (hT_supp k)
  have heq : gridDilate r w f h N = fun y => f y + ∑ k ∈ Finset.Icc 1 N, T k y := by
    ext y
    rw [add_comm (f y)]
    exact eq_add_of_sub_eq (gridDilate_telescope r hh.le N w hf y)
  have hsum_int : Integrable (fun y => ∑ k ∈ Finset.Icc 1 N, T k y) :=
    integrable_sum_Icc T hT_int N
  calc
    mass (gridDilate r w f h N) - mass f
      = (∫ y : Fin d → ℝ, (f y + ∑ k ∈ Finset.Icc 1 N, T k y)) - ∫ y : Fin d → ℝ, f y := by
          simp only [mass, heq]
    _ = ((∫ y : Fin d → ℝ, f y) + ∫ y : Fin d → ℝ, ∑ k ∈ Finset.Icc 1 N, T k y) -
          ∫ y : Fin d → ℝ, f y := by
          rw [integral_add (admissible_integrable hf) hsum_int]
    _ = ∫ y : Fin d → ℝ, ∑ k ∈ Finset.Icc 1 N, T k y := by ring
    _ = ∑ k ∈ Finset.Icc 1 N, ∫ y : Fin d → ℝ, T k y := integral_sum_Icc T hT_int N
    _ = ∑ k ∈ Finset.Icc 1 N, c k * ∫ y : Fin d → ℝ, Δf (y + v k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact integral_const_mul (c k) (fun y => Δf (y + v k))
    _ = ∑ k ∈ Finset.Icc 1 N, c k * forwardDiff r w f h := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_add_right_eq_self Δf (v k)]
          rfl
    _ = (∑ k ∈ Finset.Icc 1 N, c k) * forwardDiff r w f h := (Finset.sum_mul _ _ _).symm
    _ = (expQuot r ((N : ℝ) * h) / expQuot r h) * forwardDiff r w f h := by
          rw [geom_sum_exp r h hr hh N]

set_option linter.unusedVariables false in
lemma gridDilate_tendstoUniformly {d : ℕ} {r A : ℝ} (hr : 0 < r) (hA : 0 < A) (w : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, Admissible (g k)) (hsupp : ∀ k, ∀ y ∉ K, g k y = 0)
    (hunif : TendstoUniformly g f Filter.atTop) {N : ℕ → ℕ} (hN : ∀ k, 1 ≤ N k)
    {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k) (hNh_le : ∀ k, (N k : ℝ) * h k ≤ A)
    (hh_lim : Filter.Tendsto h Filter.atTop (nhds 0))
    (hNh_lim : Filter.Tendsto (fun k => (N k : ℝ) * h k) Filter.atTop (nhds A)) :
    TendstoUniformly (fun k y => gridDilate r w (g k) (h k) (N k) y) (dilatePlus r A w f)
      Filter.atTop := by
  obtain ⟨hf_adm, hf_supp⟩ := admissible_of_tendstoUniformly hK hg hsupp hunif
  let K_dil : Set (Fin d → ℝ) :=
    Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-A) A)
  have hK_dil : IsCompact K_dil := isCompact_dilate_support A w hK
  have h_dil_zero : ∀ y ∉ K_dil, dilatePlus r A w f y = 0 := fun y hy =>
    dilatePlus_eq_zero_of_compl hA.le le_rfl w hf_supp hy
  have h_grid_zero : ∀ k, ∀ y ∉ K_dil, gridDilate r w (g k) (h k) (N k) y = 0 := fun k y hy =>
    gridDilate_eq_zero_of_compl r (hh_pos k).le hA.le w (hNh_le k) (hsupp k) hy
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let Φ : (Fin d → ℝ) × ℝ → ℝ := fun p => Real.exp (-r * p.2) * f (p.1 + p.2 • w)
  have hΦ_cont : Continuous Φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      (hf_adm.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
  have huc : UniformContinuousOn Φ (K_dil ×ˢ Set.Icc 0 A) :=
    (hK_dil.prod isCompact_Icc).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  have hev_unif : ∀ᶠ k in Filter.atTop, ∀ z, dist (f z) (g k z) < ε / 2 :=
    (Metric.tendstoUniformly_iff.mp hunif) (ε / 2) (half_pos hε)
  have hev_h : ∀ᶠ k in Filter.atTop, h k < δ / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_lim (δ / 2) (half_pos hδ)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos k)] at hk
    exact hk
  have hev_Nh : ∀ᶠ k in Filter.atTop, A - (N k : ℝ) * h k < δ / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hNh_lim (δ / 2) (half_pos hδ)] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    linarith
  filter_upwards [hev_unif, hev_h, hev_Nh] with k hk_unif hk_h hk_Nh y
  by_cases hy : y ∈ K_dil
  · let G : ℝ := gridDilate r w (g k) (h k) (N k) y
    let D : ℝ := dilatePlus r A w f y
    have hG_le : G ≤ D + ε / 2 := by
      dsimp only [G, gridDilate]
      apply Finset.sup'_le
      intro j hj
      have hj_le : j ≤ N k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      let sj : ℝ := (j : ℝ) * h k
      have hsj_mem : sj ∈ Set.Icc 0 A :=
        ⟨mul_nonneg (Nat.cast_nonneg j) (hh_pos k).le,
          le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) (hh_pos k).le)
            (hNh_le k)⟩
      let ψ : ℝ → ℝ := fun t => Real.exp (-r * t) * f (y + t • w)
      have hψ_cont : Continuous ψ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hf_adm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hbdd : BddAbove (ψ '' Set.Icc 0 A) := (isCompact_Icc.image hψ_cont).bddAbove
      have hψ_le : ψ sj ≤ D := le_csSup hbdd ⟨sj, hsj_mem, rfl⟩
      have hexp_le : Real.exp (-r * sj) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hsj_mem.1])
      have h_abs : |g k (y + sj • w) - f (y + sj • w)| ≤ ε / 2 := by
        have h := hk_unif (y + sj • w)
        rw [Real.dist_eq, abs_sub_comm] at h
        exact h.le
      have hdiff : Real.exp (-r * sj) * g k (y + sj • w) - ψ sj ≤ ε / 2 := by
        dsimp only [ψ]
        calc
          Real.exp (-r * sj) * g k (y + sj • w) - Real.exp (-r * sj) * f (y + sj • w)
            = Real.exp (-r * sj) * (g k (y + sj • w) - f (y + sj • w)) := by ring
          _ ≤ Real.exp (-r * sj) * |g k (y + sj • w) - f (y + sj • w)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
          _ ≤ 1 * (ε / 2) := mul_le_mul hexp_le h_abs (abs_nonneg _) zero_le_one
          _ = ε / 2 := one_mul _
      linarith
    have hD_lt : D < G + ε := by
      obtain ⟨s, hs, hDs⟩ := dilatePlus_exists_mem hA.le w hf_adm.continuous y
      let j : ℕ := min (Nat.floor (s / h k)) (N k)
      have hj_le : j ≤ N k := min_le_right _ _
      have hj_mem : j ∈ Finset.range (N k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)
      let sj : ℝ := (j : ℝ) * h k
      have hsj_mem : sj ∈ Set.Icc 0 A :=
        ⟨mul_nonneg (Nat.cast_nonneg j) (hh_pos k).le,
          le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le) (hh_pos k).le)
            (hNh_le k)⟩
      have hsj_le_s : sj ≤ s := by
        dsimp only [sj]
        have hj_fl : (j : ℝ) ≤ (Nat.floor (s / h k) : ℝ) := by exact_mod_cast min_le_left _ _
        have hfl_le : (Nat.floor (s / h k) : ℝ) ≤ s / h k :=
          Nat.floor_le (div_nonneg hs.1 (hh_pos k).le)
        calc
          (j : ℝ) * h k ≤ (s / h k) * h k :=
              mul_le_mul_of_nonneg_right (le_trans hj_fl hfl_le) (hh_pos k).le
          _ = s := div_mul_cancel₀ s (hh_pos k).ne'
      have hs_sub_sj : s - sj < δ := by
        rcases le_total (Nat.floor (s / h k)) (N k) with hmin | hmin
        · have hj_eq : j = Nat.floor (s / h k) := min_eq_left hmin
          have hlt : s / h k < (j : ℝ) + 1 := by
            rw [hj_eq]
            exact Nat.lt_floor_add_one (s / h k)
          have hlt' : s < sj + h k := by
            dsimp only [sj]
            have := (div_lt_iff₀ (hh_pos k)).mp hlt
            linarith
          linarith
        · have hj_eq : j = N k := min_eq_right hmin
          have hsj_eq : sj = (N k : ℝ) * h k := by
            dsimp only [sj]
            rw [hj_eq]
          rw [hsj_eq]
          linarith [hs.2]
      have hs_dist : |s - sj| < δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hsj_le_s)]
        exact hs_sub_sj
      have hdist_prod : dist (y, s) (y, sj) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq]
        exact max_lt hδ hs_dist
      have hΦ_close : |Φ (y, s) - Φ (y, sj)| < ε / 2 := by
        have h := hδ_spec (y, s) ⟨hy, hs⟩ (y, sj) ⟨hy, hsj_mem⟩ hdist_prod
        rwa [Real.dist_eq] at h
      have hΦ_s : D = Φ (y, s) := hDs
      have hexp_le : Real.exp (-r * sj) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hsj_mem.1])
      have h_abs : |f (y + sj • w) - g k (y + sj • w)| ≤ ε / 2 := by
        have h := hk_unif (y + sj • w)
        rw [Real.dist_eq] at h
        exact h.le
      have h_val_close : Φ (y, sj) - Real.exp (-r * sj) * g k (y + sj • w) ≤ ε / 2 := by
        dsimp only [Φ]
        calc
          Real.exp (-r * sj) * f (y + sj • w) - Real.exp (-r * sj) * g k (y + sj • w)
            = Real.exp (-r * sj) * (f (y + sj • w) - g k (y + sj • w)) := by ring
          _ ≤ Real.exp (-r * sj) * |f (y + sj • w) - g k (y + sj • w)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
          _ ≤ 1 * (ε / 2) := mul_le_mul hexp_le h_abs (abs_nonneg _) zero_le_one
          _ = ε / 2 := one_mul _
      have h_le_G : Real.exp (-r * sj) * g k (y + sj • w) ≤ G :=
        (Finset.range (N k + 1)).le_sup'
          (fun m => Real.exp (-r * ((m : ℝ) * h k)) * g k (y + ((m : ℝ) * h k) • w)) hj_mem
      have h1 : Φ (y, s) - Φ (y, sj) < ε / 2 := (abs_lt.mp hΦ_close).2
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rw [h_dil_zero y hy, h_grid_zero k y hy, dist_self]
    exact hε

lemma forwardDiff_div_expQuot_tendsto_seq {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, Admissible (g k)) (hsupp : ∀ k, ∀ y ∉ K, g k y = 0)
    (hunif : TendstoUniformly g f Filter.atTop) {h : ℕ → ℝ} (hh_pos : ∀ k, 0 < h k)
    (hh_lim : Filter.Tendsto h Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => forwardDiff r w (g k) (h k) / expQuot r (h k))
      Filter.atTop (nhds (oneSidedVar r w f)) := by
  obtain ⟨hf_adm, hf_supp⟩ := admissible_of_tendstoUniformly hK hg hsupp hunif
  let h' : ℕ → ℝ := fun k => min (h k) 1
  let N : ℕ → ℕ := fun k => Nat.floor (1 / h' k)
  have hh'_pos : ∀ k, 0 < h' k := fun k => lt_min (hh_pos k) zero_lt_one
  have hh'_le : ∀ k, h' k ≤ 1 := fun k => min_le_right _ _
  have hN : ∀ k, 1 ≤ N k := fun k => by
    refine Nat.le_floor ((le_div_iff₀ (hh'_pos k)).mpr ?_)
    rw [Nat.cast_one, one_mul]
    exact hh'_le k
  have hNh_le : ∀ k, (N k : ℝ) * h' k ≤ 1 := fun k =>
    (le_div_iff₀ (hh'_pos k)).mp (Nat.floor_le (div_nonneg zero_le_one (hh'_pos k).le))
  have hev_h : ∀ᶠ k in Filter.atTop, h k ≤ 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hh_lim 1 zero_lt_one] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos k)] at hk
    exact hk.le
  have hh'_lim : Filter.Tendsto h' Filter.atTop (nhds 0) := by
    refine hh_lim.congr' ?_
    filter_upwards [hev_h] with k hk
    exact (min_eq_left hk).symm
  have hNh_lim : Filter.Tendsto (fun k => (N k : ℝ) * h' k) Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hh'_lim ε hε] with k hk
    have hlt : 1 / h' k < (N k : ℝ) + 1 := Nat.lt_floor_add_one (1 / h' k)
    have hlt' : 1 < (N k : ℝ) * h' k + h' k := by
      have := (div_lt_iff₀ (hh'_pos k)).mp hlt
      linarith
    have hle' : (N k : ℝ) * h' k ≤ 1 := hNh_le k
    rw [Real.dist_eq, sub_zero, abs_of_pos (hh'_pos k)] at hk
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hunif_grid : TendstoUniformly (fun k y => gridDilate r w (g k) (h' k) (N k) y)
      (dilatePlus r 1 w f) Filter.atTop :=
    gridDilate_tendstoUniformly hr zero_lt_one w hK hg hsupp hunif hN hh'_pos hNh_le hh'_lim
      hNh_lim
  let K_dil : Set (Fin d → ℝ) :=
    Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-1) 1)
  have hK_dil : IsCompact K_dil := isCompact_dilate_support 1 w hK
  have hmass_grid : Filter.Tendsto (fun k => mass (gridDilate r w (g k) (h' k) (N k)))
      Filter.atTop (nhds (mass (dilatePlus r 1 w f))) := by
    refine mass_tendsto_of_tendstoUniformly hK_dil
      (fun k => gridDilate_continuous r (hh'_pos k).le (N k) w (hg k))
      (continuous_dilatePlus zero_le_one w hf_adm.continuous)
      (fun k y hy => gridDilate_eq_zero_of_compl r (hh'_pos k).le zero_le_one w (hNh_le k)
        (hsupp k) hy)
      (fun y hy => dilatePlus_eq_zero_of_compl zero_le_one le_rfl w hf_supp hy)
      hunif_grid
  have hmass_g : Filter.Tendsto (fun k => mass (g k)) Filter.atTop (nhds (mass f)) :=
    mass_tendsto_of_tendstoUniformly hK (fun k => (hg k).continuous) hf_adm.continuous
      hsupp hf_supp hunif
  have hnum : Filter.Tendsto (fun k => mass (gridDilate r w (g k) (h' k) (N k)) - mass (g k))
      Filter.atTop (nhds (mass (dilatePlus r 1 w f) - mass f)) :=
    hmass_grid.sub hmass_g
  have hexp_cont : Continuous (expQuot r) :=
    (continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const r
  have hexp_lim : Filter.Tendsto (fun k => expQuot r ((N k : ℝ) * h' k)) Filter.atTop
      (nhds (expQuot r 1)) :=
    hexp_cont.continuousAt.tendsto.comp hNh_lim
  have hexp_ne : expQuot r 1 ≠ 0 := (expQuot_pos hr zero_lt_one).ne'
  have hdiv_lim : Filter.Tendsto (fun k =>
      (mass (gridDilate r w (g k) (h' k) (N k)) - mass (g k)) / expQuot r ((N k : ℝ) * h' k))
      Filter.atTop (nhds (oneSidedVar r w f)) :=
    hnum.div hexp_lim hexp_ne
  refine hdiv_lim.congr' ?_
  filter_upwards [hev_h] with k hk
  have hh'_eq : h' k = h k := min_eq_left hk
  have hNh_pos : 0 < (N k : ℝ) * h' k := by
    have h1 : (1 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hN k
    exact mul_pos (by linarith) (hh'_pos k)
  have hA_ne : expQuot r ((N k : ℝ) * h' k) ≠ 0 := (expQuot_pos hr hNh_pos).ne'
  have hgrid := gridDilate_mass_sub hr (hh'_pos k) (hN k) w (hg k)
  calc
    (mass (gridDilate r w (g k) (h' k) (N k)) - mass (g k)) / expQuot r ((N k : ℝ) * h' k)
      = ((expQuot r ((N k : ℝ) * h' k) / expQuot r (h' k)) * forwardDiff r w (g k) (h' k)) /
          expQuot r ((N k : ℝ) * h' k) := by rw [hgrid]
    _ = (expQuot r ((N k : ℝ) * h' k) / expQuot r ((N k : ℝ) * h' k)) *
          (forwardDiff r w (g k) (h' k) / expQuot r (h' k)) := by ring
    _ = 1 * (forwardDiff r w (g k) (h' k) / expQuot r (h' k)) := by rw [div_self hA_ne]
    _ = forwardDiff r w (g k) (h' k) / expQuot r (h' k) := one_mul _
    _ = forwardDiff r w (g k) (h k) / expQuot r (h k) := by rw [hh'_eq]

lemma forwardDiff_div_expQuot_tendsto {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Filter.Tendsto (fun h => forwardDiff r w f h / expQuot r h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (oneSidedVar r w f)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  by_contra h_not
  push Not at h_not
  have h_exists : ∀ n : ℕ, ∃ h : ℝ, 0 < h ∧ dist h 0 < 1 / ((n : ℝ) + 1) ∧
      ε ≤ dist (forwardDiff r w f h / expQuot r h) (oneSidedVar r w f) :=
    fun n => h_not (1 / ((n : ℝ) + 1)) (by positivity)
  choose h hh_spec using h_exists
  have hh_pos : ∀ n, 0 < h n := fun n => (hh_spec n).1
  have hh_dist : ∀ n, dist (h n) 0 < 1 / ((n : ℝ) + 1) := fun n => (hh_spec n).2.1
  have hh_eps : ∀ n, ε ≤ dist (forwardDiff r w f (h n) / expQuot r (h n)) (oneSidedVar r w f) :=
    fun n => (hh_spec n).2.2
  have hh_lim : Filter.Tendsto h Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
    refine ⟨M, fun n hn => lt_of_lt_of_le (hh_dist n) ?_⟩
    have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact le_trans hdiv_le hM.le
  let K : Set (Fin d → ℝ) := tsupport f
  have hK : IsCompact K := hf.hasCompactSupport.isCompact
  let g : ℕ → (Fin d → ℝ) → ℝ := fun _ => f
  have hg : ∀ k, Admissible (g k) := fun _ => hf
  have hsupp : ∀ k, ∀ y ∉ K, g k y = 0 := fun _ y hy =>
    Function.notMem_support.mp fun hsup => hy (subset_tsupport f hsup)
  have hunif : TendstoUniformly g f Filter.atTop :=
    Metric.tendstoUniformly_iff.mpr fun δ hδ =>
      Filter.Eventually.of_forall fun _ y => by
        dsimp only [g]
        rw [dist_self]
        exact hδ
  have hlim := forwardDiff_div_expQuot_tendsto_seq hr w hK hg hsupp hunif hh_pos hh_lim
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have hlt := hN N le_rfl
  have hle := hh_eps N
  linarith

lemma mass_dilatePlus_eq {d : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (dilatePlus r a w f) = mass f + expQuot r a * oneSidedVar r w f := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [dilatePlus_zero_radius, expQuot_zero_right, zero_mul, add_zero]
  · let K : Set (Fin d → ℝ) := tsupport f
    have hK : IsCompact K := hf.hasCompactSupport.isCompact
    let g : ℕ → (Fin d → ℝ) → ℝ := fun _ => f
    have hg : ∀ k, Admissible (g k) := fun _ => hf
    have hsupp : ∀ k, ∀ y ∉ K, g k y = 0 := fun _ y hy =>
      Function.notMem_support.mp fun hsup => hy (subset_tsupport f hsup)
    have hunif : TendstoUniformly g f Filter.atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε =>
        Filter.Eventually.of_forall fun _ y => by
          dsimp only [g]
          rw [dist_self]
          exact hε
    let N : ℕ → ℕ := fun k => k + 1
    let h : ℕ → ℝ := fun k => a / ((k : ℝ) + 1)
    have hN : ∀ k, 1 ≤ N k := fun k => Nat.succ_le_succ (Nat.zero_le k)
    have hh_pos : ∀ k, 0 < h k := fun k => div_pos ha_pos (by positivity)
    have hNh_eq : ∀ k, (N k : ℝ) * h k = a := fun k => by
      dsimp only [N, h]
      push_cast
      exact mul_div_cancel₀ a (by positivity)
    have hNh_le : ∀ k, (N k : ℝ) * h k ≤ a := fun k => (hNh_eq k).le
    have hh_lim : Filter.Tendsto h Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hη ha_pos)
      refine ⟨M, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hh_pos n)]
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
      have hlt : 1 / ((n : ℝ) + 1) < η / a := lt_of_le_of_lt hdiv_le hM
      calc
        h n = a * (1 / ((n : ℝ) + 1)) := by dsimp only [h]; ring
        _ < a * (η / a) := mul_lt_mul_of_pos_left hlt ha_pos
        _ = η := mul_div_cancel₀ η ha_pos.ne'
    have hNh_lim : Filter.Tendsto (fun k => (N k : ℝ) * h k) Filter.atTop (nhds a) := by
      simpa only [hNh_eq] using tendsto_const_nhds
    have hunif_grid : TendstoUniformly (fun k y => gridDilate r w (g k) (h k) (N k) y)
        (dilatePlus r a w f) Filter.atTop :=
      gridDilate_tendstoUniformly hr ha_pos w hK hg hsupp hunif hN hh_pos hNh_le hh_lim hNh_lim
    let K_dil : Set (Fin d → ℝ) :=
      Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-a) a)
    have hK_dil : IsCompact K_dil := isCompact_dilate_support a w hK
    have hmass_grid : Filter.Tendsto (fun k => mass (gridDilate r w (g k) (h k) (N k)))
        Filter.atTop (nhds (mass (dilatePlus r a w f))) :=
      mass_tendsto_of_tendstoUniformly hK_dil
        (fun k => gridDilate_continuous r (hh_pos k).le (N k) w (hg k))
        (continuous_dilatePlus ha_pos.le w hf.continuous)
        (fun k y hy => gridDilate_eq_zero_of_compl r (hh_pos k).le ha_pos.le w (hNh_le k)
          (hsupp k) hy)
        (fun y hy => dilatePlus_eq_zero_of_compl ha_pos.le le_rfl w
          (fun z hz => hsupp 0 z hz) hy)
        hunif_grid
    have hlim_lhs : Filter.Tendsto (fun k => mass (gridDilate r w f (h k) (N k)) - mass f)
        Filter.atTop (nhds (mass (dilatePlus r a w f) - mass f)) :=
      hmass_grid.sub tendsto_const_nhds
    have hlim_var : Filter.Tendsto (fun k => forwardDiff r w (g k) (h k) / expQuot r (h k))
        Filter.atTop (nhds (oneSidedVar r w f)) :=
      forwardDiff_div_expQuot_tendsto_seq hr w hK hg hsupp hunif hh_pos hh_lim
    have hlim_rhs : Filter.Tendsto (fun k =>
        expQuot r a * (forwardDiff r w f (h k) / expQuot r (h k)))
        Filter.atTop (nhds (expQuot r a * oneSidedVar r w f)) :=
      tendsto_const_nhds.mul hlim_var
    have heq_seq : ∀ k, mass (gridDilate r w f (h k) (N k)) - mass f =
        expQuot r a * (forwardDiff r w f (h k) / expQuot r (h k)) := fun k => by
      rw [gridDilate_mass_sub hr (hh_pos k) (hN k) w hf, hNh_eq k]
      ring
    have heq_lim : mass (dilatePlus r a w f) - mass f = expQuot r a * oneSidedVar r w f :=
      tendsto_nhds_unique (hlim_lhs.congr heq_seq) hlim_rhs
    linarith

lemma mass_sub_erodePlus {d : ℕ} {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass f - mass (erodePlus r a w f) = Real.exp (r * a) * forwardDiff r (-w) f a := by
  have he_int : Integrable (erodePlus r a w f) :=
    admissible_integrable (admissible_erodePlus ha w hf)
  have hf_int : Integrable f := admissible_integrable hf
  have hsub : mass f - mass (erodePlus r a w f) =
      ∫ y : Fin d → ℝ, max (f y - Real.exp (r * a) * f (y + a • w)) 0 := by
    calc
      mass f - mass (erodePlus r a w f)
        = (∫ y : Fin d → ℝ, f y) - ∫ y : Fin d → ℝ, erodePlus r a w f y := rfl
      _ = ∫ y : Fin d → ℝ, (f y - erodePlus r a w f y) := (integral_sub hf_int he_int).symm
      _ = ∫ y : Fin d → ℝ, max (f y - Real.exp (r * a) * f (y + a • w)) 0 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          rw [erodePlus_eq_min hr ha w hf y]
          rcases le_total (f y) (Real.exp (r * a) * f (y + a • w)) with hle | hle
          · rw [min_eq_left hle, sub_self, max_eq_right (sub_nonpos.mpr hle)]
          · rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle)]
  let φ : (Fin d → ℝ) → ℝ := fun z => max (f z - Real.exp (r * a) * f (z + a • w)) 0
  have hshift : (∫ y : Fin d → ℝ, φ y) = ∫ y : Fin d → ℝ, φ (y + a • (-w)) :=
    (integral_add_right_eq_self φ (a • (-w))).symm
  have hpt : ∀ y : Fin d → ℝ, φ (y + a • (-w)) =
      Real.exp (r * a) * max (Real.exp (-r * a) * f (y + a • (-w)) - f y) 0 := by
    intro y
    have harg : (y + a • (-w)) + a • w = y := by
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hexp_mul : Real.exp (r * a) * Real.exp (-r * a) = 1 := by
      rw [← Real.exp_add, show r * a + -r * a = 0 by ring, Real.exp_zero]
    have hexp_eq : f (y + a • (-w)) - Real.exp (r * a) * f y =
        Real.exp (r * a) * (Real.exp (-r * a) * f (y + a • (-w)) - f y) := by
      calc
        f (y + a • (-w)) - Real.exp (r * a) * f y
          = 1 * f (y + a • (-w)) - Real.exp (r * a) * f y := by rw [one_mul]
        _ = (Real.exp (r * a) * Real.exp (-r * a)) * f (y + a • (-w)) - Real.exp (r * a) * f y := by
              rw [hexp_mul]
        _ = Real.exp (r * a) * (Real.exp (-r * a) * f (y + a • (-w)) - f y) := by ring
    dsimp only [φ]
    rw [harg, hexp_eq, mul_max_zero (Real.exp_nonneg _)]
  rw [hsub, hshift]
  have h1 : (∫ y : Fin d → ℝ, φ (y + a • (-w))) =
      ∫ y : Fin d → ℝ, Real.exp (r * a) * max (Real.exp (-r * a) * f (y + a • (-w)) - f y) 0 :=
    integral_congr_ae (Filter.Eventually.of_forall hpt)
  rw [h1, integral_const_mul]
  rfl

lemma erodePlus_mass_deriv_seq {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, Admissible (g k)) (hsupp : ∀ k, ∀ y ∉ K, g k y = 0)
    (hunif : TendstoUniformly g f Filter.atTop) {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => (mass (g k) - mass (erodePlus r (a k) w (g k))) / a k)
      Filter.atTop (nhds (oneSidedVar r (-w) f)) := by
  have h1 : Filter.Tendsto (fun k => Real.exp (r * a k)) Filter.atTop (nhds 1) := by
    have hmul : Filter.Tendsto (fun k => r * a k) Filter.atTop (nhds (r * 0)) :=
      tendsto_const_nhds.mul ha_lim
    rw [mul_zero] at hmul
    have hexp : Filter.Tendsto (fun k => Real.exp (r * a k)) Filter.atTop (nhds (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hmul
    rwa [Real.exp_zero] at hexp
  have h2 : Filter.Tendsto (fun k => expQuot r (a k) / a k) Filter.atTop (nhds 1) :=
    (expQuot_div_tendsto_one hr).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ha_lim (Filter.Eventually.of_forall fun k => ha_pos k))
  have h3 : Filter.Tendsto (fun k => forwardDiff r (-w) (g k) (a k) / expQuot r (a k))
      Filter.atTop (nhds (oneSidedVar r (-w) f)) :=
    forwardDiff_div_expQuot_tendsto_seq hr (-w) hK hg hsupp hunif ha_pos ha_lim
  have hprod : Filter.Tendsto (fun k =>
      Real.exp (r * a k) * (expQuot r (a k) / a k) *
        (forwardDiff r (-w) (g k) (a k) / expQuot r (a k)))
      Filter.atTop (nhds (1 * 1 * oneSidedVar r (-w) f)) :=
    (h1.mul h2).mul h3
  rw [one_mul, one_mul] at hprod
  refine hprod.congr fun k => ?_
  have hexp_ne : expQuot r (a k) ≠ 0 := (expQuot_pos hr (ha_pos k)).ne'
  rw [mass_sub_erodePlus hr.le (ha_pos k).le w (hg k)]
  calc
    Real.exp (r * a k) * (expQuot r (a k) / a k) *
        (forwardDiff r (-w) (g k) (a k) / expQuot r (a k))
      = (expQuot r (a k) / expQuot r (a k)) *
          ((Real.exp (r * a k) * forwardDiff r (-w) (g k) (a k)) / a k) := by ring
    _ = 1 * ((Real.exp (r * a k) * forwardDiff r (-w) (g k) (a k)) / a k) := by
          rw [div_self hexp_ne]
    _ = (Real.exp (r * a k) * forwardDiff r (-w) (g k) (a k)) / a k := one_mul _

lemma erode_mass_deriv_seq {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) {g : ℕ → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ k, Admissible (g k)) (hsupp : ∀ k, ∀ y ∉ K, g k y = 0)
    (hunif : TendstoUniformly g f Filter.atTop) {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_lim : Filter.Tendsto a Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => (mass (g k) - mass (erode r (a k) w (g k))) / a k)
      Filter.atTop (nhds (symmVar r w f)) := by
  obtain ⟨hf_adm, _⟩ := admissible_of_tendstoUniformly hK hg hsupp hunif
  let g' : ℕ → (Fin d → ℝ) → ℝ := fun k => erodePlus r (a k) w (g k)
  have hg' : ∀ k, Admissible (g' k) := fun k => admissible_erodePlus (ha_pos k).le w (hg k)
  have hsupp' : ∀ k, ∀ y ∉ K, g' k y = 0 := fun k y hy =>
    erodePlus_eq_zero_of_compl (ha_pos k).le w (admissible_nonneg (hg k)) (hsupp k) hy
  have hunif' : TendstoUniformly g' f Filter.atTop :=
    erodePlus_tendstoUniformly hr.le w (fun k => (ha_pos k).le) ha_lim hg hf_adm hunif
  have hlim1 : Filter.Tendsto (fun k => (mass (g k) - mass (g' k)) / a k)
      Filter.atTop (nhds (oneSidedVar r (-w) f)) :=
    erodePlus_mass_deriv_seq hr w hK hg hsupp hunif ha_pos ha_lim
  have hlim2 : Filter.Tendsto (fun k => (mass (g' k) - mass (erodePlus r (a k) (-w) (g' k))) / a k)
      Filter.atTop (nhds (oneSidedVar r w f)) := by
    simpa only [neg_neg] using
      erodePlus_mass_deriv_seq hr (-w) hK hg' hsupp' hunif' ha_pos ha_lim
  have hsum : Filter.Tendsto (fun k =>
      (mass (g' k) - mass (erodePlus r (a k) (-w) (g' k))) / a k +
        (mass (g k) - mass (g' k)) / a k)
      Filter.atTop (nhds (symmVar r w f)) :=
    hlim2.add hlim1
  refine hsum.congr fun k => ?_
  have heq_erode : erode r (a k) w (g k) = erodePlus r (a k) (-w) (g' k) := by
    ext y
    exact erode_eq_erodePlus_comp hr.le (ha_pos k).le w (hg k).continuous
      (admissible_nonneg (hg k)) y
  rw [heq_erode]
  ring

lemma oneSidedVar_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    0 ≤ oneSidedVar r w f := by
  have hf_int : Integrable f := admissible_integrable hf
  have hd_int : Integrable (dilatePlus r 1 w f) :=
    admissible_integrable (admissible_dilatePlus zero_le_one w hf)
  have hle : mass f ≤ mass (dilatePlus r 1 w f) :=
    integral_mono hf_int hd_int (self_le_dilatePlus zero_le_one w hf.continuous)
  exact div_nonneg (sub_nonneg.mpr hle) (expQuot_pos hr zero_lt_one).le

lemma symmVar_nonneg {d : ℕ} {r : ℝ} (hr : 0 < r) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    0 ≤ symmVar r w f :=
  add_nonneg (oneSidedVar_nonneg hr w hf) (oneSidedVar_nonneg hr (-w) hf)

lemma oneSidedVar_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    oneSidedVar r w (fun y => c * f y) = c * oneSidedVar r w f := by
  unfold oneSidedVar
  have hdil : dilatePlus r 1 w (fun y => c * f y) = fun y => c * dilatePlus r 1 w f y := by
    ext y
    exact dilatePlus_smul hc r 1 w f y
  rw [hdil, mass_smul, mass_smul]
  ring

lemma symmVar_smul {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (r : ℝ) (w : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    symmVar r w (fun y => c * f y) = c * symmVar r w f := by
  unfold symmVar
  rw [oneSidedVar_smul hc, oneSidedVar_smul hc]
  ring

private lemma dilatePlus_one_sub_le {d : ℕ} (r : ℝ) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    dilatePlus r 1 w f y - dilatePlus r 1 w g y ≤ Real.exp |r| * ε := by
  obtain ⟨s, hs, hfx⟩ := dilatePlus_exists_mem zero_le_one w hf y
  have hψ : Continuous (fun v : ℝ => Real.exp (-r * v) * g (y + v • w)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (hg.comp (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun v : ℝ => Real.exp (-r * v) * g (y + v • w)) '' Set.Icc 0 1) :=
    (isCompact_Icc.image hψ).bddAbove
  have hgx : Real.exp (-r * s) * g (y + s • w) ≤ dilatePlus r 1 w g y :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hexp_le : Real.exp (-r * s) ≤ Real.exp |r| := by
    apply Real.exp_le_exp.mpr
    have h1 : -r * s ≤ |-r * s| := le_abs_self _
    have h2 : |-r * s| = |r| * |s| := by rw [abs_mul, abs_neg]
    have h3 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; exact hs.2
    calc
      -r * s ≤ |r| * |s| := h1.trans_eq h2
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left h3 (abs_nonneg r)
      _ = |r| := mul_one _
  have hdiff : Real.exp (-r * s) * f (y + s • w) - Real.exp (-r * s) * g (y + s • w) ≤
      Real.exp |r| * ε := by
    calc
      Real.exp (-r * s) * f (y + s • w) - Real.exp (-r * s) * g (y + s • w)
        = Real.exp (-r * s) * (f (y + s • w) - g (y + s • w)) := by ring
      _ ≤ Real.exp (-r * s) * |f (y + s • w) - g (y + s • w)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ Real.exp |r| * ε :=
          mul_le_mul hexp_le (hε _) (abs_nonneg _) (Real.exp_nonneg _)
  linarith

private lemma dilatePlus_one_dist_le {d : ℕ} (r : ℝ) (w : Fin d → ℝ)
    {f g : (Fin d → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {ε : ℝ} (hε : ∀ z, |f z - g z| ≤ ε) (y : Fin d → ℝ) :
    |dilatePlus r 1 w f y - dilatePlus r 1 w g y| ≤ Real.exp |r| * ε := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hε' : ∀ z, |g z - f z| ≤ ε := fun z => by rw [abs_sub_comm]; exact hε z
    linarith [dilatePlus_one_sub_le r w hg hf hε' y]
  · exact dilatePlus_one_sub_le r w hf hg hε y

lemma oneSidedVar_tendsto_of_tendstoUniformly {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    (r : ℝ) (w : Fin d → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {g : ι → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ i, Admissible (g i)) (hsupp : ∀ i, ∀ y ∉ K, g i y = 0)
    (hunif : TendstoUniformly g f l) :
    Filter.Tendsto (fun i => oneSidedVar r w (g i)) l (nhds (oneSidedVar r w f)) := by
  obtain ⟨hf_adm, hf_supp⟩ := admissible_of_tendstoUniformly hK hg hsupp hunif
  let K_dil : Set (Fin d → ℝ) :=
    Set.image2 (· + ·) K ((fun s : ℝ => (-s) • w) '' Set.Icc (-1) 1)
  have hK_dil : IsCompact K_dil := isCompact_dilate_support 1 w hK
  have hunif_dil : TendstoUniformly (fun i y => dilatePlus r 1 w (g i) y)
      (dilatePlus r 1 w f) l := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * Real.exp |r|)
    have hδ : 0 < δ := by positivity
    filter_upwards [(Metric.tendstoUniformly_iff.mp hunif) δ hδ] with i hi y
    have hi_abs : ∀ z, |f z - g i z| ≤ δ := fun z => by
      rw [← Real.dist_eq]
      exact (hi z).le
    have hbound := dilatePlus_one_dist_le r w hf_adm.continuous (hg i).continuous hi_abs y
    have hmul : Real.exp |r| * δ = ε / 2 := by
      dsimp only [δ]
      calc
        Real.exp |r| * (ε / (2 * Real.exp |r|))
          = (Real.exp |r| / Real.exp |r|) * (ε / 2) := by ring
        _ = 1 * (ε / 2) := by rw [div_self (Real.exp_pos _).ne']
        _ = ε / 2 := one_mul _
    rw [Real.dist_eq]
    linarith
  have hmass_dil : Filter.Tendsto (fun i => mass (dilatePlus r 1 w (g i))) l
      (nhds (mass (dilatePlus r 1 w f))) :=
    mass_tendsto_of_tendstoUniformly hK_dil
      (fun i => continuous_dilatePlus zero_le_one w (hg i).continuous)
      (continuous_dilatePlus zero_le_one w hf_adm.continuous)
      (fun i y hy => dilatePlus_eq_zero_of_compl zero_le_one le_rfl w (hsupp i) hy)
      (fun y hy => dilatePlus_eq_zero_of_compl zero_le_one le_rfl w hf_supp hy)
      hunif_dil
  have hmass_g : Filter.Tendsto (fun i => mass (g i)) l (nhds (mass f)) :=
    mass_tendsto_of_tendstoUniformly hK (fun i => (hg i).continuous) hf_adm.continuous
      hsupp hf_supp hunif
  have hnum := hmass_dil.sub hmass_g
  have hmul_lim : Filter.Tendsto (fun i => (mass (dilatePlus r 1 w (g i)) - mass (g i)) *
      (expQuot r 1)⁻¹) l (nhds ((mass (dilatePlus r 1 w f) - mass f) * (expQuot r 1)⁻¹)) :=
    hnum.mul tendsto_const_nhds
  unfold oneSidedVar
  simpa only [div_eq_mul_inv] using hmul_lim

lemma symmVar_tendsto_of_tendstoUniformly {d : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    (r : ℝ) (w : Fin d → ℝ) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {g : ι → (Fin d → ℝ) → ℝ} {f : (Fin d → ℝ) → ℝ}
    (hg : ∀ i, Admissible (g i)) (hsupp : ∀ i, ∀ y ∉ K, g i y = 0)
    (hunif : TendstoUniformly g f l) :
    Filter.Tendsto (fun i => symmVar r w (g i)) l (nhds (symmVar r w f)) :=
  (oneSidedVar_tendsto_of_tendstoUniformly r w hK hg hsupp hunif).add
    (oneSidedVar_tendsto_of_tendstoUniformly r (-w) hK hg hsupp hunif)

end KomlosConjecture.Analysis.Variation

import Main.Foundation.InnerProduct
import Main.Init.Cosine1D
import Main.Init.GaussianMixture1D
import Main.Analysis.LogConcave
import Main.Analysis.Admissible
import Main.Init.GaussianMixtureND
import Main.Recovery.SupportFunctional
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.CosineND

open MeasureTheory Filter Set
open scoped ENNReal Topology
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Init.Cosine1D
open KomlosConjecture.Init.GaussianMixture1D
open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Init.GaussianMixtureND
open KomlosConjecture.Recovery.SupportFunctional

noncomputable def prodCosine {d : ℕ} (y : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, p1 (y i)

noncomputable def prodCosineDeriv {d : ℕ} (w y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, w i * p1' (y i) * ∏ k ∈ Finset.univ.erase i, p1 (y k)

noncomputable def tanLinSum {d : ℕ} (w y : Fin d → ℝ) : ℝ :=
  -∑ i : Fin d, w i * Real.tan (y i / 2)

def openPiCube (d : ℕ) : Set (Fin d → ℝ) :=
  {y | ∀ i, |y i| < Real.pi}

lemma prodCosine_nonneg {d : ℕ} (y : Fin d → ℝ) : 0 ≤ prodCosine y := by
  unfold prodCosine
  exact Finset.prod_nonneg fun i _ => p1_nonneg (y i)

lemma prodCosine_even {d : ℕ} : EvenFun (prodCosine (d := d)) := by
  intro y
  unfold prodCosine
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, p1_even]

lemma prodCosine_continuous {d : ℕ} : Continuous (prodCosine (d := d)) := by
  unfold prodCosine
  exact continuous_finsetProd Finset.univ fun i _ => p1_continuous.comp (continuous_apply i)

lemma prodCosine_eq_zero_of_not_mem_piCube {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∉ piCubeSet d) : prodCosine y = 0 := by
  have h_exists : ∃ i : Fin d, ¬ |y i| ≤ Real.pi := by
    by_contra h_all
    exact hy fun i => by
      by_contra hi
      exact h_all ⟨i, hi⟩
  obtain ⟨i, hi⟩ := h_exists
  unfold prodCosine
  exact Finset.prod_eq_zero (Finset.mem_univ i) (p1_eq_zero_of_pi_le (not_le.mp hi).le)

lemma prodCosine_hasCompactSupport {d : ℕ} : HasCompactSupport (prodCosine (d := d)) :=
  HasCompactSupport.intro (piCube d).isCompact
    (fun _ hy => prodCosine_eq_zero_of_not_mem_piCube hy)

lemma prodCosine_logConcave {d : ℕ} : LogConcave (prodCosine (d := d)) := by
  have h_coord : ∀ i : Fin d, LogConcave (fun y : Fin d → ℝ => p1 (y i)) := by
    intro i
    refine ⟨fun y => p1_nonneg (y i), fun x y t ht0 ht1 => ?_⟩
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      p1_logConcave (x i) (y i) t ht0 ht1
  have h_finset : ∀ s : Finset (Fin d),
      LogConcave (fun y : Fin d → ℝ => ∏ i ∈ s, p1 (y i)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.prod_empty]
      exact logConcave_const (by norm_num : (0 : ℝ) ≤ 1)
    · intro a t ha ih
      have h_eq : (fun y : Fin d → ℝ => ∏ i ∈ insert a t, p1 (y i)) =
          fun y => p1 (y a) * ∏ i ∈ t, p1 (y i) := by
        ext y
        rw [Finset.prod_insert ha]
      rw [h_eq]
      exact logConcave_mul (h_coord a) ih
  exact h_finset Finset.univ

lemma prodCosine_admissible {d : ℕ} : Admissible (prodCosine (d := d)) where
  continuous := prodCosine_continuous
  hasCompactSupport := prodCosine_hasCompactSupport
  logConcave := prodCosine_logConcave

private lemma piFinSuccAbove_zero_symm_apply {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  ext i
  rw [Fin.consEquiv_apply]

private lemma prodCosine_cons {d : ℕ} (y₀ : ℝ) (y' : Fin d → ℝ) :
    prodCosine (Fin.cons y₀ y') = p1 y₀ * prodCosine y' := by
  unfold prodCosine
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma prodCosine_mass_eq_one (d : ℕ) : mass (prodCosine (d := d)) = 1 := by
  unfold mass
  induction d with
  | zero =>
    have h_eq : (fun y : Fin 0 → ℝ => prodCosine y) = fun _ => 1 := by
      ext y
      simp [prodCosine]
    rw [h_eq, integral_const, measureReal_def, volume_pi, Measure.pi_empty_univ,
      ENNReal.toReal_one, smul_eq_mul, mul_one]
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he :
        MeasurePreserving (⇑e.symm)
          (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    rw [← he.map_eq, integral_map_equiv]
    have h_eq :
        (fun p : ℝ × (Fin d → ℝ) => prodCosine (e.symm p)) =
          fun p => p1 p.1 * prodCosine p.2 := by
      ext p
      rw [piFinSuccAbove_zero_symm_apply, prodCosine_cons]
    have h_prod_int :
        ∫ p : ℝ × (Fin d → ℝ), p1 p.1 * prodCosine p.2 =
          (∫ x : ℝ, p1 x) * ∫ y : Fin d → ℝ, prodCosine y :=
      integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin d → ℝ)))
        p1 prodCosine
    rw [h_eq, h_prod_int, p1_integral_eq_one, ih, mul_one]

private lemma openPiCube_eq_univ_pi (d : ℕ) :
    openPiCube d = Set.pi Set.univ (fun _ : Fin d => Set.Ioo (-Real.pi) Real.pi) := by
  ext y
  constructor
  · intro hy i _
    exact abs_lt.mp (hy i)
  · intro hy i
    exact abs_lt.mpr (hy i (Set.mem_univ i))

lemma prodCosine_suppBody_eq_piCube (d : ℕ) :
    suppBody (prodCosine (d := d)) = piCubeSet d := by
  rw [suppBody_eq_closure_pos prodCosine_admissible]
  have hpos : {y : Fin d → ℝ | 0 < prodCosine y} = openPiCube d := by
    ext y
    change 0 < prodCosine y ↔ y ∈ openPiCube d
    constructor
    · intro h i
      by_contra hge
      have hzero : prodCosine y = 0 := by
        unfold prodCosine
        exact Finset.prod_eq_zero (Finset.mem_univ i) (p1_eq_zero_of_pi_le (not_lt.mp hge))
      linarith
    · intro hy
      unfold prodCosine
      exact Finset.prod_pos fun i _ => p1_pos_iff.mpr (hy i)
  have hpiCube :
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) = piCubeSet d := by
    ext y
    constructor
    · intro hy i
      exact abs_le.mpr (hy i (Set.mem_univ i))
    · intro hy i _
      exact abs_le.mp (hy i)
  rw [hpos, openPiCube_eq_univ_pi, closure_pi_set]
  simp_rw [closure_Ioo (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≠ Real.pi)]
  exact hpiCube

lemma prodCosine_ray_hasDerivAt {d : ℕ} (w y : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => prodCosine (y + t • w)) (prodCosineDeriv w (y + s • w)) s := by
  have h_each : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasDerivAt (fun t : ℝ => p1 ((y + t • w) i)) (w i * p1' ((y + s • w) i)) s := by
    intro i _
    have h_aff : HasDerivAt (fun t : ℝ => y i + t * w i) (w i) s := by
      refine ((hasDerivAt_const s (y i)).add ((hasDerivAt_id' s).mul_const (w i))).congr_deriv ?_
      ring
    have h_comp :
        HasDerivAt (fun t : ℝ => p1 (y i + t * w i)) (p1' (y i + s * w i) * w i) s := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp (h := fun t : ℝ => y i + t * w i) s
          (p1_hasDerivAt (y i + s * w i)) h_aff
    have h_eq_fn : (fun t : ℝ => p1 ((y + t • w) i)) = fun t : ℝ => p1 (y i + t * w i) := by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_eq_fn]
    refine h_comp.congr_deriv ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h_prod := HasDerivAt.fun_finsetProd h_each
  have h_fn : (fun t : ℝ => prodCosine (y + t • w)) =
      fun t : ℝ => ∏ i ∈ (Finset.univ : Finset (Fin d)), p1 ((y + t • w) i) := rfl
  rw [h_fn]
  refine h_prod.congr_deriv ?_
  unfold prodCosineDeriv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

lemma prodCosineDeriv_continuous {d : ℕ} (w : Fin d → ℝ) :
    Continuous (prodCosineDeriv w) := by
  unfold prodCosineDeriv
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  refine (continuous_const.mul (p1'_continuous.comp (continuous_apply i))).mul ?_
  exact continuous_finsetProd (Finset.univ.erase i) fun k _ =>
    p1_continuous.comp (continuous_apply k)

private lemma p1'_eq_zero_of_pi_le {t : ℝ} (ht : Real.pi ≤ |t|) : p1' t = 0 := by
  unfold p1'
  rcases lt_or_eq_of_le ht with h | h
  · simp [not_le_of_gt h]
  · have hcos : Real.cos (t / 2) = 0 := by
      rcases (abs_eq Real.pi_pos.le).mp h.symm with rfl | rfl
      · exact Real.cos_pi_div_two
      · rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
    simp [hcos]

lemma prodCosineDeriv_eq_zero_of_not_mem_openPiCube {d : ℕ} (w : Fin d → ℝ)
    {y : Fin d → ℝ} (hy : y ∉ openPiCube d) : prodCosineDeriv w y = 0 := by
  have h_exists : ∃ i : Fin d, ¬ |y i| < Real.pi := by
    by_contra h_all
    exact hy fun i => by
      by_contra hi
      exact h_all ⟨i, hi⟩
  obtain ⟨i₀, hi₀⟩ := h_exists
  have hpi : Real.pi ≤ |y i₀| := not_lt.mp hi₀
  have hp1 : p1 (y i₀) = 0 := p1_eq_zero_of_pi_le hpi
  have hp1' : p1' (y i₀) = 0 := p1'_eq_zero_of_pi_le hpi
  unfold prodCosineDeriv
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi
    rw [hp1', mul_zero, zero_mul]
  · have h_mem : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩
    rw [Finset.prod_eq_zero h_mem hp1, mul_zero]

lemma prodCosineDeriv_eq_tanLinSum {d : ℕ} (w : Fin d → ℝ) {y : Fin d → ℝ}
    (hy : y ∈ openPiCube d) :
    prodCosineDeriv w y = tanLinSum w y * prodCosine y := by
  unfold prodCosineDeriv tanLinSum prodCosine
  have h_term : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      w i * p1' (y i) * ∏ k ∈ Finset.univ.erase i, p1 (y k) =
        -(w i * Real.tan (y i / 2)) * ∏ k : Fin d, p1 (y k) := by
    intro i _
    calc w i * p1' (y i) * ∏ k ∈ Finset.univ.erase i, p1 (y k)
        = w i * (-Real.tan (y i / 2) * p1 (y i)) * ∏ k ∈ Finset.univ.erase i, p1 (y k) := by
          rw [p1_deriv_eq_tan (hy i)]
      _ = -(w i * Real.tan (y i / 2)) * (p1 (y i) * ∏ k ∈ Finset.univ.erase i, p1 (y k)) := by
          ring
      _ = -(w i * Real.tan (y i / 2)) * ∏ k : Fin d, p1 (y k) := by
          rw [Finset.mul_prod_erase Finset.univ (fun k => p1 (y k)) (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl h_term, ← Finset.sum_mul, Finset.sum_neg_distrib]

lemma prodCosine_eq_zero_of_not_mem_openPiCube {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∉ openPiCube d) : prodCosine y = 0 := by
  have h_exists : ∃ i : Fin d, ¬ |y i| < Real.pi := by
    by_contra h_all
    exact hy fun i => by
      by_contra hi
      exact h_all ⟨i, hi⟩
  obtain ⟨i, hi⟩ := h_exists
  unfold prodCosine
  exact Finset.prod_eq_zero (Finset.mem_univ i) (p1_eq_zero_of_pi_le (not_lt.mp hi))

private lemma eucDot_cons {d : ℕ} (w : Fin (d + 1) → ℝ) (x₀ : ℝ) (x' : Fin d → ℝ) :
    eucDot w (Fin.cons x₀ x') = w 0 * x₀ + eucDot (Fin.tail w) x' := by
  unfold eucDot
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private lemma prodTanCosinePdf_cons {d : ℕ} (t₀ : ℝ) (t' : Fin d → ℝ) :
    prodTanCosinePdf (Fin.cons t₀ t') = tanCosinePdf t₀ * prodTanCosinePdf t' := by
  unfold prodTanCosinePdf
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma integrable_abs_mul_tanCosinePdf :
    Integrable (fun s : ℝ => |s| * tanCosinePdf s) := by
  refine (integrable_inv_one_add_sq.const_mul (2 / Real.pi)).mono'
    (continuous_abs.measurable.mul measurable_tanCosinePdf).aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hden0 : 1 + s ^ 2 ≠ 0 := hden.ne'
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg s) (tanCosinePdf_nonneg s))]
  unfold tanCosinePdf
  have h_abs : |s| ≤ 1 + s ^ 2 := by
    nlinarith [sq_nonneg (|s| - 1), sq_abs s]
  calc |s| * (2 / (Real.pi * (1 + s ^ 2) ^ 2))
      ≤ (1 + s ^ 2) * (2 / (Real.pi * (1 + s ^ 2) ^ 2)) := by gcongr
    _ = 2 / Real.pi * (1 + s ^ 2)⁻¹ := by field_simp

private lemma integrable_prodTanCosinePdf (d : ℕ) :
    Integrable (prodTanCosinePdf (d := d)) := by
  induction d with
  | zero =>
    have h0 : ∫ t : Fin 0 → ℝ, prodTanCosinePdf t = 1 := by
      have h_eq : (fun t : Fin 0 → ℝ => prodTanCosinePdf t) = fun _ => 1 := by
        ext t
        simp [prodTanCosinePdf]
      rw [h_eq, integral_const, measureReal_def, volume_pi, Measure.pi_empty_univ,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
    exact integrable_of_integral_eq_one h0
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he :
        MeasurePreserving (⇑e.symm)
          (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    rw [← he.map_eq, ← integrableOn_univ, integrableOn_map_equiv,
      Set.preimage_univ, integrableOn_univ]
    have h_eq :
        (prodTanCosinePdf (d := d + 1) ∘ ⇑e.symm) =
          fun p : ℝ × (Fin d → ℝ) => tanCosinePdf p.1 * prodTanCosinePdf p.2 := by
      ext p
      dsimp [Function.comp]
      rw [piFinSuccAbove_zero_symm_apply, prodTanCosinePdf_cons]
    rw [h_eq]
    exact integrable_tanCosinePdf.mul_prod ih

lemma integrable_eucDot_prodTanCosine {d : ℕ} (w : Fin d → ℝ) :
    Integrable (fun t : Fin d → ℝ => |eucDot w t| * prodTanCosinePdf t) := by
  induction d with
  | zero =>
    have h0 : (fun t : Fin 0 → ℝ => |eucDot w t| * prodTanCosinePdf t) = fun _ => 0 := by
      ext t
      simp [eucDot]
    rw [h0, ← integrableOn_univ]
    exact integrableOn_zero
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he :
        MeasurePreserving (⇑e.symm)
          (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    rw [← he.map_eq, ← integrableOn_univ, integrableOn_map_equiv,
      Set.preimage_univ, integrableOn_univ]
    have h_eq :
        ((fun t : Fin (d + 1) → ℝ => |eucDot w t| * prodTanCosinePdf t) ∘ ⇑e.symm) =
          fun p : ℝ × (Fin d → ℝ) =>
            |eucDot w (Fin.cons p.1 p.2)| * (tanCosinePdf p.1 * prodTanCosinePdf p.2) := by
      ext p
      dsimp [Function.comp]
      rw [piFinSuccAbove_zero_symm_apply, prodTanCosinePdf_cons]
    rw [h_eq]
    let dom : ℝ × (Fin d → ℝ) → ℝ := fun p =>
      (|w 0| * (|p.1| * tanCosinePdf p.1)) * prodTanCosinePdf p.2 +
        tanCosinePdf p.1 * (|eucDot (Fin.tail w) p.2| * prodTanCosinePdf p.2)
    have hdom : Integrable dom :=
      ((integrable_abs_mul_tanCosinePdf.const_mul |w 0|).mul_prod (integrable_prodTanCosinePdf d)).add
        (integrable_tanCosinePdf.mul_prod (ih (Fin.tail w)))
    have hmeas : Measurable (fun p : ℝ × (Fin d → ℝ) =>
        |eucDot w (Fin.cons p.1 p.2)| * (tanCosinePdf p.1 * prodTanCosinePdf p.2)) := by
      have h_dot : Measurable (fun p : ℝ × (Fin d → ℝ) => eucDot w (Fin.cons p.1 p.2)) := by
        have h_eq_dot :
            (fun p : ℝ × (Fin d → ℝ) => eucDot w (Fin.cons p.1 p.2)) =
              fun p => w 0 * p.1 + eucDot (Fin.tail w) p.2 := by
          ext p
          exact eucDot_cons w p.1 p.2
        rw [h_eq_dot]
        exact (measurable_const.mul measurable_fst).add
          ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_snd)
      exact (continuous_abs.measurable.comp h_dot).mul
        ((measurable_tanCosinePdf.comp measurable_fst).mul
          (measurable_prodTanCosinePdf.comp measurable_snd))
    refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h_nn :
        0 ≤ |eucDot w (Fin.cons p.1 p.2)| * (tanCosinePdf p.1 * prodTanCosinePdf p.2) :=
      mul_nonneg (abs_nonneg _)
        (mul_nonneg (tanCosinePdf_nonneg p.1) (prodTanCosinePdf_nonneg p.2))
    rw [Real.norm_eq_abs, abs_of_nonneg h_nn, eucDot_cons]
    have h_tri : |w 0 * p.1 + eucDot (Fin.tail w) p.2| ≤
        |w 0| * |p.1| + |eucDot (Fin.tail w) p.2| := by
      simpa only [abs_mul] using abs_add_le (w 0 * p.1) (eucDot (Fin.tail w) p.2)
    have h_pdf_nn : 0 ≤ tanCosinePdf p.1 * prodTanCosinePdf p.2 :=
      mul_nonneg (tanCosinePdf_nonneg p.1) (prodTanCosinePdf_nonneg p.2)
    calc |w 0 * p.1 + eucDot (Fin.tail w) p.2| * (tanCosinePdf p.1 * prodTanCosinePdf p.2)
        ≤ (|w 0| * |p.1| + |eucDot (Fin.tail w) p.2|) *
            (tanCosinePdf p.1 * prodTanCosinePdf p.2) :=
          mul_le_mul_of_nonneg_right h_tri h_pdf_nn
      _ = dom p := by dsimp [dom]; ring

private lemma measurable_tan : Measurable Real.tan := by
  have h : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable

private lemma measurable_finset_sum {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [measurable_const]
  · intro a t ha ih hf
    have h_eq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma measurableSet_openPiCube (d : ℕ) : MeasurableSet (openPiCube d) := by
  have h_eq : openPiCube d = ⋂ i : Fin d, (fun y : Fin d → ℝ => |y i|) ⁻¹' Set.Iio Real.pi := by
    ext y
    simp [openPiCube]
  rw [h_eq]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Iio.preimage (continuous_abs.comp (continuous_apply i)).measurable

private lemma volume_restrict_openPiCube (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (openPiCube d) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) := by
  rw [openPiCube_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]

private lemma measurePreserving_piFinSuccAbove_openPiCube (d : ℕ) :
    MeasurePreserving (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0))
      ((volume : Measure (Fin (d + 1) → ℝ)).restrict (openPiCube (d + 1)))
      (((volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)).prod
        ((volume : Measure (Fin d → ℝ)).restrict (openPiCube d))) := by
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)) 0
  rwa [← volume_restrict_openPiCube (d + 1), ← volume_restrict_openPiCube d] at h

private lemma eucDot_tan_cons {d : ℕ} (w : Fin (d + 1) → ℝ) (y₀ : ℝ) (y' : Fin d → ℝ) :
    eucDot w (fun i => Real.tan (Fin.cons (α := fun _ => ℝ) y₀ y' i / 2)) =
      w 0 * Real.tan (y₀ / 2) + eucDot (Fin.tail w) (fun j => Real.tan (y' j / 2)) := by
  unfold eucDot
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

section

open Classical

private lemma lintegral_p1_tan_change_of_vars {g : ℝ → ENNReal} (hg : Measurable g) :
    ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (t / 2)) * ENNReal.ofReal (p1 t) =
      ∫⁻ s : ℝ, g s * ENNReal.ofReal (tanCosinePdf s) := by
  let gR : ℕ → ℝ → ℝ := fun n s =>
    if g s ≤ ENNReal.ofReal (n : ℝ) then (g s).toReal else (n : ℝ)
  let gE : ℕ → ℝ → ENNReal := fun n s => ENNReal.ofReal (gR n s)
  have hgR_meas : ∀ n : ℕ, Measurable (gR n) := fun n =>
    Measurable.ite (measurableSet_Iic.preimage hg) (Measurable.ennreal_toReal hg) measurable_const
  have hgR_nonneg : ∀ n : ℕ, ∀ s : ℝ, 0 ≤ gR n s := fun n s => by
    dsimp [gR]
    split_ifs
    · exact ENNReal.toReal_nonneg
    · exact Nat.cast_nonneg n
  have hgR_le : ∀ n : ℕ, ∀ s : ℝ, gR n s ≤ (n : ℝ) := fun n s => by
    dsimp [gR]
    split_ifs with hle
    · by_contra hgt
      rw [not_le] at hgt
      have hpos : 0 < (g s).toReal := lt_of_le_of_lt (Nat.cast_nonneg n) hgt
      have hne : g s ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
      have hlt : ENNReal.ofReal (n : ℝ) < ENNReal.ofReal (g s).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hgt
      rw [ENNReal.ofReal_toReal hne] at hlt
      exact not_le_of_gt hlt hle
    · exact le_rfl
  have hgE_eq : ∀ n : ℕ, ∀ s : ℝ,
      gE n s = if g s ≤ ENNReal.ofReal (n : ℝ) then g s else ENNReal.ofReal (n : ℝ) := by
    intro n s
    dsimp [gE, gR]
    split_ifs with hle
    · exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
    · rfl
  have hgE_le : ∀ n : ℕ, ∀ s : ℝ, gE n s ≤ g s := fun n s => by
    rw [hgE_eq n s]
    split_ifs with hle
    · exact le_rfl
    · exact (not_le.mp hle).le
  have hgE_mono : Monotone gE := by
    intro m n hmn s
    rw [hgE_eq m s, hgE_eq n s]
    have hmn' : ENNReal.ofReal (m : ℝ) ≤ ENNReal.ofReal (n : ℝ) :=
      ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn)
    split_ifs with hm hn hn
    · exact le_rfl
    · exact absurd (hm.trans hmn') hn
    · exact (not_le.mp hm).le
    · exact hmn'
  have hgE_iSup_mul : ∀ s : ℝ, ∀ {r : ℝ}, 0 ≤ r →
      (⨆ n : ℕ, gE n s * ENNReal.ofReal r) = g s * ENNReal.ofReal r := by
    intro s r hr
    refine le_antisymm ?_ ?_
    · refine iSup_le fun n => ?_
      exact mul_le_mul (hgE_le n s) le_rfl zero_le zero_le
    · by_cases htop : g s = ⊤
      · rcases hr.eq_or_lt with rfl | hr_pos
        · simp only [ENNReal.ofReal_zero, mul_zero, iSup_const, le_rfl]
        · have h_eq_top : (⨆ n : ℕ, gE n s * ENNReal.ofReal r) = ⊤ := by
            by_contra hne
            set S : ENNReal := ⨆ n : ℕ, gE n s * ENNReal.ofReal r
            obtain ⟨n, hn⟩ := exists_nat_ge (S.toReal / r + 1)
            have hlt : S.toReal < (n : ℝ) * r := by
              have h1 : S.toReal / r < (n : ℝ) := by linarith
              exact (div_lt_iff₀ hr_pos).mp h1
            have hnot : ¬ g s ≤ ENNReal.ofReal (n : ℝ) := fun h =>
              ENNReal.ofReal_ne_top (le_antisymm le_top (htop ▸ h))
            have hterm : gE n s * ENNReal.ofReal r = ENNReal.ofReal ((n : ℝ) * r) := by
              rw [hgE_eq n s, ite_eq_right hnot, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
            have hleS : ENNReal.ofReal ((n : ℝ) * r) ≤ S := by
              rw [← hterm]
              exact le_iSup (fun m => gE m s * ENNReal.ofReal r) n
            have hn_pos : 0 < (n : ℝ) := by
              have hdiv : 0 ≤ S.toReal / r := div_nonneg ENNReal.toReal_nonneg hr_pos.le
              linarith
            have hS_pos : 0 < (n : ℝ) * r := mul_pos hn_pos hr_pos
            have hlt_enn : ENNReal.ofReal S.toReal < ENNReal.ofReal ((n : ℝ) * r) :=
              (ENNReal.ofReal_lt_ofReal_iff hS_pos).mpr hlt
            rw [ENNReal.ofReal_toReal hne] at hlt_enn
            exact not_le_of_gt hlt_enn hleS
          rw [h_eq_top]
          exact le_top
      · obtain ⟨n, hn⟩ := exists_nat_ge (g s).toReal
        have hle : g s ≤ ENNReal.ofReal (n : ℝ) := by
          have h' := ENNReal.ofReal_le_ofReal hn
          rwa [ENNReal.ofReal_toReal htop] at h'
        have hterm : gE n s * ENNReal.ofReal r = g s * ENNReal.ofReal r := by
          rw [hgE_eq n s, ite_eq_left hle]
        rw [← hterm]
        exact le_iSup (fun m => gE m s * ENNReal.ofReal r) n
  have h_n_eq : ∀ n : ℕ,
      ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, gE n (Real.tan (t / 2)) * ENNReal.ofReal (p1 t) =
        ∫⁻ s : ℝ, gE n s * ENNReal.ofReal (tanCosinePdf s) := by
    intro n
    have h_lhs_int :
        IntegrableOn (fun t : ℝ => gR n (Real.tan (t / 2)) * p1 t) (Set.Ioo (-Real.pi) Real.pi) := by
      have h_meas : Measurable (fun t : ℝ => gR n (Real.tan (t / 2)) * p1 t) :=
        ((hgR_meas n).comp (measurable_tan.comp (continuous_id.div_const 2).measurable)).mul
          p1_continuous.measurable
      refine (p1_integrable.const_mul (n : ℝ)).integrableOn.mono'
        h_meas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      have h_nn : 0 ≤ gR n (Real.tan (t / 2)) * p1 t :=
        mul_nonneg (hgR_nonneg n _) (p1_nonneg t)
      rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
      exact mul_le_mul_of_nonneg_right (hgR_le n _) (p1_nonneg t)
    have h_rhs_int : Integrable (fun s : ℝ => gR n s * tanCosinePdf s) := by
      have h_meas : Measurable (fun s : ℝ => gR n s * tanCosinePdf s) :=
        (hgR_meas n).mul measurable_tanCosinePdf
      refine (integrable_tanCosinePdf.const_mul (n : ℝ)).mono'
        h_meas.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
      have h_nn : 0 ≤ gR n s * tanCosinePdf s :=
        mul_nonneg (hgR_nonneg n s) (tanCosinePdf_nonneg s)
      rw [Real.norm_eq_abs, abs_of_nonneg h_nn]
      exact mul_le_mul_of_nonneg_right (hgR_le n s) (tanCosinePdf_nonneg s)
    have h_bochner := p1_tan_change_of_vars (hgR_meas n) (hgR_nonneg n)
    have h_ofReal :
        ENNReal.ofReal (∫ t in Set.Ioo (-Real.pi) Real.pi, gR n (Real.tan (t / 2)) * p1 t) =
          ENNReal.ofReal (∫ s : ℝ, gR n s * tanCosinePdf s) := by
      unfold tanCosinePdf
      rw [h_bochner]
    rw [ofReal_integral_eq_lintegral_ofReal h_lhs_int
          (Eventually.of_forall fun t => mul_nonneg (hgR_nonneg n _) (p1_nonneg t)),
        ofReal_integral_eq_lintegral_ofReal h_rhs_int
          (Eventually.of_forall fun s => mul_nonneg (hgR_nonneg n s) (tanCosinePdf_nonneg s))]
      at h_ofReal
    have h_lhs_congr :
        (∫⁻ t in Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal (gR n (Real.tan (t / 2)) * p1 t)) =
          ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, gE n (Real.tan (t / 2)) * ENNReal.ofReal (p1 t) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      exact ENNReal.ofReal_mul (hgR_nonneg n _)
    have h_rhs_congr :
        (∫⁻ s : ℝ, ENNReal.ofReal (gR n s * tanCosinePdf s)) =
          ∫⁻ s : ℝ, gE n s * ENNReal.ofReal (tanCosinePdf s) := by
      refine lintegral_congr fun s => ?_
      exact ENNReal.ofReal_mul (hgR_nonneg n s)
    rw [← h_lhs_congr, ← h_rhs_congr]
    exact h_ofReal
  have h_lhs_sup :
      (∫⁻ t in Set.Ioo (-Real.pi) Real.pi, g (Real.tan (t / 2)) * ENNReal.ofReal (p1 t)) =
        ⨆ n : ℕ, ∫⁻ t in Set.Ioo (-Real.pi) Real.pi, gE n (Real.tan (t / 2)) * ENNReal.ofReal (p1 t) := by
    have h_eq :
        (fun t : ℝ => g (Real.tan (t / 2)) * ENNReal.ofReal (p1 t)) =
          fun t => ⨆ n : ℕ, gE n (Real.tan (t / 2)) * ENNReal.ofReal (p1 t) := by
      ext t
      exact (hgE_iSup_mul (Real.tan (t / 2)) (p1_nonneg t)).symm
    rw [h_eq]
    refine lintegral_iSup ?_ ?_
    · intro n
      exact ((ENNReal.measurable_ofReal.comp (hgR_meas n)).comp
        (measurable_tan.comp (continuous_id.div_const 2).measurable)).mul
        (ENNReal.measurable_ofReal.comp p1_continuous.measurable)
    · intro m n hmn t
      exact mul_le_mul (hgE_mono hmn _) le_rfl zero_le zero_le
  have h_rhs_sup :
      (∫⁻ s : ℝ, g s * ENNReal.ofReal (tanCosinePdf s)) =
        ⨆ n : ℕ, ∫⁻ s : ℝ, gE n s * ENNReal.ofReal (tanCosinePdf s) := by
    have h_eq :
        (fun s : ℝ => g s * ENNReal.ofReal (tanCosinePdf s)) =
          fun s => ⨆ n : ℕ, gE n s * ENNReal.ofReal (tanCosinePdf s) := by
      ext s
      exact (hgE_iSup_mul s (tanCosinePdf_nonneg s)).symm
    rw [h_eq]
    refine lintegral_iSup ?_ ?_
    · intro n
      exact (ENNReal.measurable_ofReal.comp (hgR_meas n)).mul
        (ENNReal.measurable_ofReal.comp measurable_tanCosinePdf)
    · intro m n hmn s
      exact mul_le_mul (hgE_mono hmn s) le_rfl zero_le zero_le
  rw [h_lhs_sup, h_rhs_sup]
  congr 1
  ext n
  exact h_n_eq n

private lemma lintegral_prodCosine_eucDot {d : ℕ} (w : Fin d → ℝ) {h : ℝ → ENNReal}
    (hh : Measurable h) :
    ∫⁻ y in openPiCube d,
        h (eucDot w (fun i => Real.tan (y i / 2))) * ENNReal.ofReal (prodCosine y) =
      ∫⁻ t : Fin d → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t) := by
  induction d generalizing h with
  | zero =>
    have h_open0 : openPiCube 0 = Set.univ := by
      ext y
      simp [openPiCube]
    have h_lhs :
        (∫⁻ y in openPiCube 0,
          h (eucDot w (fun i => Real.tan (y i / 2))) * ENNReal.ofReal (prodCosine y)) = h 0 := by
      have h_eq :
          (fun y : Fin 0 → ℝ =>
            h (eucDot w (fun i => Real.tan (y i / 2))) * ENNReal.ofReal (prodCosine y)) =
            fun _ => h 0 := by
        ext y
        simp [eucDot, prodCosine]
      rw [h_open0, setLIntegral_univ, h_eq, lintegral_const, volume_pi, Measure.pi_empty_univ,
        mul_one]
    have h_rhs :
        (∫⁻ t : Fin 0 → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) = h 0 := by
      have h_eq :
          (fun t : Fin 0 → ℝ => h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) =
            fun _ => h 0 := by
        ext t
        simp [eucDot, prodTanCosinePdf]
      rw [h_eq, lintegral_const, volume_pi, Measure.pi_empty_univ, mul_one]
    rw [h_lhs, h_rhs]
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    let μ_cube : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (-Real.pi) Real.pi)
    let ν_cube : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (openPiCube d)
    have he_cube :
        MeasurePreserving (⇑e.symm) (μ_cube.prod ν_cube)
          ((volume : Measure (Fin (d + 1) → ℝ)).restrict (openPiCube (d + 1))) :=
      (measurePreserving_piFinSuccAbove_openPiCube d).symm
    have he_full :
        MeasurePreserving (⇑e.symm)
          ((volume : Measure ℝ).prod (volume : Measure (Fin d → ℝ)))
          (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    have h_dot_tan_meas :
        Measurable (fun y : Fin (d + 1) → ℝ => eucDot w (fun i => Real.tan (y i / 2))) := by
      unfold eucDot
      exact measurable_finset_sum Finset.univ fun i _ =>
        measurable_const.mul (measurable_tan.comp ((continuous_apply i).div_const 2).measurable)
    have h_dot_tan_d_meas :
        Measurable (fun y' : Fin d → ℝ => eucDot (Fin.tail w) (fun j => Real.tan (y' j / 2))) := by
      unfold eucDot
      exact measurable_finset_sum Finset.univ fun j _ =>
        measurable_const.mul (measurable_tan.comp ((continuous_apply j).div_const 2).measurable)
    have h_lhs_meas : Measurable (fun y : Fin (d + 1) → ℝ =>
        h (eucDot w (fun i => Real.tan (y i / 2))) * ENNReal.ofReal (prodCosine y)) :=
      (hh.comp h_dot_tan_meas).mul (ENNReal.measurable_ofReal.comp prodCosine_continuous.measurable)
    let F : ℝ × (Fin d → ℝ) → ENNReal := fun p =>
      h (w 0 * Real.tan (p.1 / 2) + eucDot (Fin.tail w) (fun j => Real.tan (p.2 j / 2))) *
        (ENNReal.ofReal (p1 p.1) * ENNReal.ofReal (prodCosine p.2))
    have hF_meas : Measurable F :=
      (hh.comp ((measurable_const.mul
        (measurable_tan.comp (continuous_fst.div_const 2).measurable)).add
        (h_dot_tan_d_meas.comp measurable_snd))).mul
        ((ENNReal.measurable_ofReal.comp (p1_continuous.measurable.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (prodCosine_continuous.measurable.comp measurable_snd)))
    calc (∫⁻ y in openPiCube (d + 1),
          h (eucDot w (fun i => Real.tan (y i / 2))) * ENNReal.ofReal (prodCosine y))
        = ∫⁻ p : ℝ × (Fin d → ℝ),
            h (eucDot w (fun i => Real.tan ((e.symm p) i / 2))) *
              ENNReal.ofReal (prodCosine (e.symm p)) ∂(μ_cube.prod ν_cube) := by
          rw [← he_cube.map_eq, lintegral_map h_lhs_meas he_cube.measurable]
      _ = ∫⁻ p : ℝ × (Fin d → ℝ), F p ∂(μ_cube.prod ν_cube) := by
          refine lintegral_congr fun p => ?_
          dsimp [F]
          rw [piFinSuccAbove_zero_symm_apply, eucDot_tan_cons, prodCosine_cons,
            ENNReal.ofReal_mul (p1_nonneg p.1)]
      _ = ∫⁻ y₀ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ y' in openPiCube d, F (y₀, y') :=
          lintegral_prod (μ := μ_cube) (ν := ν_cube) F hF_meas.aemeasurable
      _ = ∫⁻ y₀ in Set.Ioo (-Real.pi) Real.pi,
            (∫⁻ y' in openPiCube d,
              h (w 0 * Real.tan (y₀ / 2) + eucDot (Fin.tail w) (fun j => Real.tan (y' j / 2))) *
                ENNReal.ofReal (prodCosine y')) *
              ENNReal.ofReal (p1 y₀) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun y₀ _ => ?_
          have h_in_meas : Measurable (fun y' : Fin d → ℝ =>
              h (w 0 * Real.tan (y₀ / 2) + eucDot (Fin.tail w) (fun j => Real.tan (y' j / 2))) *
                ENNReal.ofReal (prodCosine y')) :=
            (hh.comp (measurable_const.add h_dot_tan_d_meas)).mul
              (ENNReal.measurable_ofReal.comp prodCosine_continuous.measurable)
          rw [← lintegral_mul_const (ENNReal.ofReal (p1 y₀)) h_in_meas]
          refine lintegral_congr fun y' => ?_
          dsimp [F]
          rw [mul_assoc, mul_comm (ENNReal.ofReal (prodCosine y')) (ENNReal.ofReal (p1 y₀)),
            ← mul_assoc]
      _ = ∫⁻ y₀ in Set.Ioo (-Real.pi) Real.pi,
            (∫⁻ t' : Fin d → ℝ,
              h (w 0 * Real.tan (y₀ / 2) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (prodTanCosinePdf t')) *
              ENNReal.ofReal (p1 y₀) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun y₀ _ => ?_
          congr 1
          have hy₀_meas : Measurable (fun x : ℝ => h (w 0 * Real.tan (y₀ / 2) + x)) :=
            hh.comp (continuous_const.add continuous_id).measurable
          exact ih (Fin.tail w) hy₀_meas
      _ = ∫⁻ t₀ : ℝ,
            (∫⁻ t' : Fin d → ℝ,
              h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (prodTanCosinePdf t')) *
              ENNReal.ofReal (tanCosinePdf t₀) := by
          let G : ℝ → ENNReal := fun s =>
            ∫⁻ t' : Fin d → ℝ,
              h (w 0 * s + eucDot (Fin.tail w) t') * ENNReal.ofReal (prodTanCosinePdf t')
          have hG_arg_meas : Measurable (fun p : ℝ × (Fin d → ℝ) =>
              h (w 0 * p.1 + eucDot (Fin.tail w) p.2) * ENNReal.ofReal (prodTanCosinePdf p.2)) :=
            (hh.comp ((measurable_const.mul measurable_fst).add
              ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_snd))).mul
              (ENNReal.measurable_ofReal.comp (measurable_prodTanCosinePdf.comp measurable_snd))
          have hG_meas : Measurable G := Measurable.lintegral_prod_right' hG_arg_meas
          exact lintegral_p1_tan_change_of_vars hG_meas
      _ = ∫⁻ p : ℝ × (Fin d → ℝ),
            h (w 0 * p.1 + eucDot (Fin.tail w) p.2) *
              (ENNReal.ofReal (tanCosinePdf p.1) * ENNReal.ofReal (prodTanCosinePdf p.2)) := by
          let F_out : ℝ × (Fin d → ℝ) → ENNReal := fun p =>
            h (w 0 * p.1 + eucDot (Fin.tail w) p.2) *
              (ENNReal.ofReal (tanCosinePdf p.1) * ENNReal.ofReal (prodTanCosinePdf p.2))
          have hF_out_meas : Measurable F_out :=
            (hh.comp ((measurable_const.mul measurable_fst).add
              ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_snd))).mul
              ((ENNReal.measurable_ofReal.comp (measurable_tanCosinePdf.comp measurable_fst)).mul
                (ENNReal.measurable_ofReal.comp (measurable_prodTanCosinePdf.comp measurable_snd)))
          have h_in : ∀ t₀ : ℝ,
              (∫⁻ t' : Fin d → ℝ,
                h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (prodTanCosinePdf t')) *
                ENNReal.ofReal (tanCosinePdf t₀) = ∫⁻ t' : Fin d → ℝ, F_out (t₀, t') := by
            intro t₀
            have h_t'_meas : Measurable (fun t' : Fin d → ℝ =>
                h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (prodTanCosinePdf t')) :=
              (hh.comp (measurable_const.add (continuous_eucDot_right (Fin.tail w)).measurable)).mul
                (ENNReal.measurable_ofReal.comp measurable_prodTanCosinePdf)
            rw [← lintegral_mul_const (ENNReal.ofReal (tanCosinePdf t₀)) h_t'_meas]
            refine lintegral_congr fun t' => ?_
            dsimp [F_out]
            rw [mul_assoc, mul_comm (ENNReal.ofReal (prodTanCosinePdf t'))
              (ENNReal.ofReal (tanCosinePdf t₀)), ← mul_assoc]
          simp_rw [h_in]
          exact (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin d → ℝ)))
            F_out hF_out_meas.aemeasurable).symm
      _ = ∫⁻ t : Fin (d + 1) → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t) := by
          have h_rhs_meas : Measurable (fun t : Fin (d + 1) → ℝ =>
              h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) :=
            (hh.comp (continuous_eucDot_right w).measurable).mul
              (ENNReal.measurable_ofReal.comp measurable_prodTanCosinePdf)
          rw [← he_full.map_eq, lintegral_map h_rhs_meas he_full.measurable]
          refine lintegral_congr fun p => ?_
          rw [piFinSuccAbove_zero_symm_apply, eucDot_cons, prodTanCosinePdf_cons,
            ENNReal.ofReal_mul (tanCosinePdf_nonneg p.1)]

lemma integral_prodCosine_tanLinSum {d : ℕ} (w : Fin d → ℝ) {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ s, 0 ≤ h s) {C : ℝ}
    (hC : ∀ s, h s ≤ C * (1 + |s|)) :
    Integrable (fun y : Fin d → ℝ => (if y ∈ openPiCube d then h (tanLinSum w y) else 0) * prodCosine y) ∧
    ∫ y : Fin d → ℝ, (if y ∈ openPiCube d then h (tanLinSum w y) else 0) * prodCosine y =
      ∫ u in posOrthant d, (∫ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * stdGaussPdf z) * prodChi2_3Pdf u := by
  let F_tan : (Fin d → ℝ) → ℝ := fun y =>
    (if y ∈ openPiCube d then h (tanLinSum w y) else 0) * prodCosine y
  let F_euc : (Fin d → ℝ) → ℝ := fun y =>
    (if y ∈ openPiCube d then h (eucDot w (fun i => Real.tan (y i / 2))) else 0) * prodCosine y
  have h_open_neg : ∀ y : Fin d → ℝ, (-y ∈ openPiCube d ↔ y ∈ openPiCube d) := by
    intro y
    change (∀ i, |(-y) i| < Real.pi) ↔ ∀ i, |y i| < Real.pi
    simp only [Pi.neg_apply, abs_neg]
  have h_tan_neg : ∀ y : Fin d → ℝ,
      tanLinSum w (-y) = eucDot w (fun i => Real.tan (y i / 2)) := by
    intro y
    unfold tanLinSum eucDot
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, neg_div, Real.tan_neg]
    ring
  have h_F_neg : ∀ y : Fin d → ℝ, F_tan (-y) = F_euc y := by
    intro y
    dsimp [F_tan, F_euc]
    rw [prodCosine_even y, h_tan_neg y]
    by_cases hy : y ∈ openPiCube d
    · have hny : -y ∈ openPiCube d := (h_open_neg y).mpr hy
      rw [ite_eq_left hny, ite_eq_left hy]
    · have hny : -y ∉ openPiCube d := fun h => hy ((h_open_neg y).mp h)
      rw [ite_eq_right hny, ite_eq_right hy]
  let negEquiv : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    { toFun := Neg.neg
      invFun := Neg.neg
      left_inv := neg_neg
      right_inv := neg_neg
      measurable_toFun := continuous_neg.measurable
      measurable_invFun := continuous_neg.measurable }
  have h_neg_map :
      Measure.map (⇑negEquiv) (volume : Measure (Fin d → ℝ)) = volume :=
    Measure.map_neg_eq_self volume
  have h_int_iff : Integrable F_tan ↔ Integrable F_euc := by
    have h1 : Integrable F_tan (Measure.map (⇑negEquiv) (volume : Measure (Fin d → ℝ))) ↔
        Integrable (F_tan ∘ ⇑negEquiv) (volume : Measure (Fin d → ℝ)) := by
      rw [← integrableOn_univ, integrableOn_map_equiv, Set.preimage_univ, integrableOn_univ]
    rw [h_neg_map] at h1
    have h_comp : (F_tan ∘ ⇑negEquiv) = F_euc := funext h_F_neg
    rwa [h_comp] at h1
  have h_int_eq : ∫ y : Fin d → ℝ, F_tan y = ∫ y : Fin d → ℝ, F_euc y := by
    calc ∫ y : Fin d → ℝ, F_tan y
        = ∫ y : Fin d → ℝ, F_tan y ∂(Measure.map (⇑negEquiv) volume) := by rw [h_neg_map]
      _ = ∫ y : Fin d → ℝ, F_tan (negEquiv y) := integral_map_equiv negEquiv F_tan
      _ = ∫ y : Fin d → ℝ, F_euc y := integral_congr_ae (Eventually.of_forall h_F_neg)
  let G_tan : (Fin d → ℝ) → ℝ := fun t => h (eucDot w t) * prodTanCosinePdf t
  have hG_meas : Measurable G_tan :=
    (hh_meas.comp (continuous_eucDot_right w).measurable).mul measurable_prodTanCosinePdf
  have hG_nonneg : ∀ t : Fin d → ℝ, 0 ≤ G_tan t := fun t =>
    mul_nonneg (hh_nonneg _) (prodTanCosinePdf_nonneg t)
  have hG_int : Integrable G_tan := by
    have h_dom :
        Integrable (fun t : Fin d → ℝ =>
          C * (prodTanCosinePdf t + |eucDot w t| * prodTanCosinePdf t)) :=
      ((integrable_prodTanCosinePdf d).add (integrable_eucDot_prodTanCosine w)).const_mul C
    refine h_dom.mono' hG_meas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_nonneg t)]
    dsimp [G_tan]
    calc h (eucDot w t) * prodTanCosinePdf t
        ≤ (C * (1 + |eucDot w t|)) * prodTanCosinePdf t :=
          mul_le_mul_of_nonneg_right (hC (eucDot w t)) (prodTanCosinePdf_nonneg t)
      _ = C * (prodTanCosinePdf t + |eucDot w t| * prodTanCosinePdf t) := by ring
  have h_dot_tan_meas :
      Measurable (fun y : Fin d → ℝ => eucDot w (fun i => Real.tan (y i / 2))) := by
    unfold eucDot
    exact measurable_finset_sum Finset.univ fun i _ =>
      measurable_const.mul (measurable_tan.comp ((continuous_apply i).div_const 2).measurable)
  have hFeuc_meas : Measurable F_euc :=
    (Measurable.ite (measurableSet_openPiCube d) (hh_meas.comp h_dot_tan_meas) measurable_const).mul
      prodCosine_continuous.measurable
  have hFeuc_nonneg : ∀ y : Fin d → ℝ, 0 ≤ F_euc y := fun y => by
    dsimp [F_euc]
    refine mul_nonneg ?_ (prodCosine_nonneg y)
    split_ifs
    · exact hh_nonneg _
    · exact le_rfl
  have h_lint_eq :
      ∫⁻ y : Fin d → ℝ, ENNReal.ofReal (F_euc y) = ENNReal.ofReal (∫ t : Fin d → ℝ, G_tan t) := by
    have hh_enn_meas : Measurable (fun x : ℝ => ENNReal.ofReal (h x)) :=
      ENNReal.measurable_ofReal.comp hh_meas
    have h_ind_eq :
        (fun y : Fin d → ℝ => ENNReal.ofReal (F_euc y)) =
          (openPiCube d).indicator
            (fun y => ENNReal.ofReal (h (eucDot w (fun i => Real.tan (y i / 2)))) *
              ENNReal.ofReal (prodCosine y)) := by
      ext y
      by_cases hy : y ∈ openPiCube d
      · simp only [F_euc, Set.indicator_of_mem hy, ite_eq_left hy,
          ENNReal.ofReal_mul (hh_nonneg _)]
      · simp only [F_euc, Set.indicator_of_notMem hy, ite_eq_right hy, zero_mul,
          ENNReal.ofReal_zero]
    rw [h_ind_eq, lintegral_indicator (measurableSet_openPiCube d),
      lintegral_prodCosine_eucDot w hh_enn_meas]
    have hG_enn :
        (fun t : Fin d → ℝ => ENNReal.ofReal (h (eucDot w t)) * ENNReal.ofReal (prodTanCosinePdf t)) =
          fun t => ENNReal.ofReal (G_tan t) := by
      ext t
      dsimp [G_tan]
      exact (ENNReal.ofReal_mul (hh_nonneg _)).symm
    rw [hG_enn]
    exact (ofReal_integral_eq_lintegral_ofReal hG_int (Eventually.of_forall hG_nonneg)).symm
  have hFeuc_int : Integrable F_euc := by
    refine (lintegral_ofReal_ne_top_iff_integrable hFeuc_meas.aestronglyMeasurable
      (Eventually.of_forall hFeuc_nonneg)).mp ?_
    rw [h_lint_eq]
    exact ENNReal.ofReal_ne_top
  have hFeuc_eq : ∫ y : Fin d → ℝ, F_euc y = ∫ t : Fin d → ℝ, G_tan t := by
    have h_ofReal :
        ENNReal.ofReal (∫ y : Fin d → ℝ, F_euc y) = ENNReal.ofReal (∫ t : Fin d → ℝ, G_tan t) := by
      rw [← h_lint_eq]
      exact ofReal_integral_eq_lintegral_ofReal hFeuc_int (Eventually.of_forall hFeuc_nonneg)
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hFeuc_nonneg)
      (integral_nonneg hG_nonneg)).mp h_ofReal
  refine ⟨h_int_iff.mpr hFeuc_int, ?_⟩
  rw [h_int_eq, hFeuc_eq]
  exact integral_prodTanCosine_eq_chi2_gauss w hh_meas hh_nonneg hG_int

end

end KomlosConjecture.Init.CosineND

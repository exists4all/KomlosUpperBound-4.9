import Main.Foundation.InnerProduct
import Main.Init.GaussianMixture1D
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.GaussianMixtureND

open MeasureTheory Filter Set
open scoped ENNReal Topology
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Init.GaussianMixture1D

noncomputable def prodStdGaussPdf {d : ℕ} (g : Fin d → ℝ) : ℝ :=
  ∏ i, stdGaussPdf (g i)

noncomputable def prodChi2_3Pdf {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∏ i, chi2_3Pdf (u i)

noncomputable def prodTanCosinePdf {d : ℕ} (t : Fin d → ℝ) : ℝ :=
  ∏ i, tanCosinePdf (t i)

def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  {u | ∀ i, 0 < u i}

noncomputable def scaleVar {d : ℕ} (w u : Fin d → ℝ) : ℝ :=
  ∑ i, (w i) ^ 2 / u i

lemma prodStdGaussPdf_pos {d : ℕ} (g : Fin d → ℝ) : 0 < prodStdGaussPdf g := by
  unfold prodStdGaussPdf
  exact Finset.prod_pos fun i _ => stdGaussPdf_pos (g i)

lemma prodStdGaussPdf_nonneg {d : ℕ} (g : Fin d → ℝ) : 0 ≤ prodStdGaussPdf g :=
  (prodStdGaussPdf_pos g).le

lemma prodChi2_3Pdf_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ prodChi2_3Pdf u := by
  unfold prodChi2_3Pdf
  exact Finset.prod_nonneg fun i _ => chi2_3Pdf_nonneg (u i)

lemma prodTanCosinePdf_pos {d : ℕ} (t : Fin d → ℝ) : 0 < prodTanCosinePdf t := by
  unfold prodTanCosinePdf
  exact Finset.prod_pos fun i _ => tanCosinePdf_pos (t i)

lemma prodTanCosinePdf_nonneg {d : ℕ} (t : Fin d → ℝ) : 0 ≤ prodTanCosinePdf t :=
  (prodTanCosinePdf_pos t).le

private lemma measurable_finset_prod {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp [measurable_const]
  · intro a t ha ih hf
    have h_eq : (fun x => ∏ i ∈ insert a t, f i x) = fun x => f a x * ∏ i ∈ t, f i x := by
      ext x
      rw [Finset.prod_insert ha]
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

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

lemma measurable_prodStdGaussPdf {d : ℕ} : Measurable (prodStdGaussPdf (d := d)) := by
  unfold prodStdGaussPdf
  exact measurable_finset_prod Finset.univ fun i _ =>
    measurable_stdGaussPdf.comp (continuous_apply i).measurable

lemma measurable_prodChi2_3Pdf {d : ℕ} : Measurable (prodChi2_3Pdf (d := d)) := by
  unfold prodChi2_3Pdf
  exact measurable_finset_prod Finset.univ fun i _ =>
    measurable_chi2_3Pdf.comp (continuous_apply i).measurable

lemma measurable_prodTanCosinePdf {d : ℕ} : Measurable (prodTanCosinePdf (d := d)) := by
  unfold prodTanCosinePdf
  exact measurable_finset_prod Finset.univ fun i _ =>
    measurable_tanCosinePdf.comp (continuous_apply i).measurable

lemma measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) := by
  have h_eq : posOrthant d = ⋂ i : Fin d, (fun u : Fin d → ℝ => u i) ⁻¹' Set.Ioi 0 := by
    ext u
    simp [posOrthant]
  rw [h_eq]
  exact MeasurableSet.iInter fun i => measurableSet_Ioi.preimage (continuous_apply i).measurable

lemma measurable_scaleVar {d : ℕ} (w : Fin d → ℝ) : Measurable (scaleVar w) := by
  unfold scaleVar
  exact measurable_finset_sum Finset.univ fun i _ =>
    measurable_const.div (continuous_apply i).measurable

private lemma measurable_ofReal_stdGaussPdf :
    Measurable (fun g : ℝ => ENNReal.ofReal (stdGaussPdf g)) :=
  ENNReal.measurable_ofReal.comp measurable_stdGaussPdf

private lemma lintegral_stdGaussPdf_eq_one :
    ∫⁻ g : ℝ, ENNReal.ofReal (stdGaussPdf g) = 1 := by
  have h_nn : 0 ≤ᵐ[(volume : Measure ℝ)] stdGaussPdf :=
    Eventually.of_forall stdGaussPdf_nonneg
  have h_int : Integrable stdGaussPdf :=
    integrable_of_integral_eq_one stdGaussPdf_integral_eq_one
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn, stdGaussPdf_integral_eq_one,
    ENNReal.ofReal_one]

private lemma integrable_chi2_3Pdf_Ioi :
    Integrable chi2_3Pdf ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
  integrable_of_integral_eq_one chi2_3Pdf_integral_eq_one

private lemma integrable_chi2_3Pdf_inv_Ioi :
    Integrable (fun u : ℝ => u⁻¹ * chi2_3Pdf u)
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
  integrable_of_integral_eq_one chi2_3Pdf_inv_moment_eq_one

private lemma posOrthant_eq_univ_pi (d : ℕ) :
    posOrthant d = Set.univ.pi (fun _ : Fin d => Set.Ioi (0 : ℝ)) := by
  ext u
  simp [posOrthant]

private lemma volume_restrict_posOrthant (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (posOrthant d) =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
  rw [posOrthant_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]

private lemma measurePreserving_piFinSuccAbove_posOrthant (d : ℕ) :
    MeasurePreserving (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0))
      ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1)))
      (((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))).prod
        ((volume : Measure (Fin d → ℝ)).restrict (posOrthant d))) := by
  have h := measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) 0
  rwa [← volume_restrict_posOrthant (d + 1), ← volume_restrict_posOrthant d] at h

private lemma piFinSuccAbove_zero_symm_apply {d : ℕ} (p : ℝ × (Fin d → ℝ)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0).symm p =
      Fin.cons p.1 p.2 := by
  rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  ext i
  rw [Fin.consEquiv_apply]

private lemma eucDot_cons {d : ℕ} (w : Fin (d + 1) → ℝ) (x₀ : ℝ) (x' : Fin d → ℝ) :
    eucDot w (Fin.cons x₀ x') = w 0 * x₀ + eucDot (Fin.tail w) x' := by
  unfold eucDot
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private lemma eucSq_succ {d : ℕ} (w : Fin (d + 1) → ℝ) :
    eucSq w = (w 0) ^ 2 + eucSq (Fin.tail w) := by
  unfold eucSq
  rw [Fin.sum_univ_succ]
  rfl

private lemma prodStdGaussPdf_cons {d : ℕ} (g₀ : ℝ) (g' : Fin d → ℝ) :
    prodStdGaussPdf (Fin.cons g₀ g') = stdGaussPdf g₀ * prodStdGaussPdf g' := by
  unfold prodStdGaussPdf
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma prodChi2_3Pdf_cons {d : ℕ} (u₀ : ℝ) (u' : Fin d → ℝ) :
    prodChi2_3Pdf (Fin.cons u₀ u') = chi2_3Pdf u₀ * prodChi2_3Pdf u' := by
  unfold prodChi2_3Pdf
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma prodTanCosinePdf_cons {d : ℕ} (t₀ : ℝ) (t' : Fin d → ℝ) :
    prodTanCosinePdf (Fin.cons t₀ t') = tanCosinePdf t₀ * prodTanCosinePdf t' := by
  unfold prodTanCosinePdf
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

private lemma scaleVar_cons {d : ℕ} (w : Fin (d + 1) → ℝ) (u₀ : ℝ) (u' : Fin d → ℝ) :
    scaleVar w (Fin.cons u₀ u') = (w 0) ^ 2 / u₀ + scaleVar (Fin.tail w) u' := by
  unfold scaleVar
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

private lemma scaleVar_nonneg {d : ℕ} (w : Fin d → ℝ) {u : Fin d → ℝ} (hu : u ∈ posOrthant d) :
    0 ≤ scaleVar w u := by
  unfold scaleVar
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hu i).le

private lemma lintegral_gaussian_2d_linear (a b : ℝ) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f (a * p.1 + b * p.2) * ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2) =
      ∫⁻ z : ℝ, f (Real.sqrt (a ^ 2 + b ^ 2) * z) * ENNReal.ofReal (stdGaussPdf z) := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha2 : a ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb2 : b ^ 2 = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have ha : a = 0 := sq_eq_zero_iff.mp ha2
    have hb : b = 0 := sq_eq_zero_iff.mp hb2
    subst ha; subst hb
    have hP_meas : Measurable (fun p : ℝ × ℝ =>
        f 0 * (ENNReal.ofReal (stdGaussPdf p.1) * ENNReal.ofReal (stdGaussPdf p.2))) :=
      measurable_const.mul
        ((ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd)))
    have h_lhs :
        (∫⁻ p : ℝ × ℝ,
          f (0 * p.1 + 0 * p.2) * ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2)) = f 0 := by
      calc (∫⁻ p : ℝ × ℝ,
            f (0 * p.1 + 0 * p.2) * ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2))
          = ∫⁻ p : ℝ × ℝ,
              f 0 * (ENNReal.ofReal (stdGaussPdf p.1) * ENNReal.ofReal (stdGaussPdf p.2)) := by
            refine lintegral_congr fun p => ?_
            simp only [zero_mul, add_zero, ENNReal.ofReal_mul (stdGaussPdf_nonneg p.1)]
        _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ,
              f 0 * (ENNReal.ofReal (stdGaussPdf x) * ENNReal.ofReal (stdGaussPdf y)) :=
            lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
              _ hP_meas.aemeasurable
        _ = ∫⁻ x : ℝ, f 0 * ENNReal.ofReal (stdGaussPdf x) := by
            refine lintegral_congr fun x => ?_
            simp_rw [← mul_assoc]
            rw [lintegral_const_mul (f 0 * ENNReal.ofReal (stdGaussPdf x))
              measurable_ofReal_stdGaussPdf, lintegral_stdGaussPdf_eq_one, mul_one]
        _ = f 0 := by
            rw [lintegral_const_mul (f 0) measurable_ofReal_stdGaussPdf,
              lintegral_stdGaussPdf_eq_one, mul_one]
    have h_rhs :
        (∫⁻ z : ℝ, f (Real.sqrt (0 ^ 2 + 0 ^ 2) * z) * ENNReal.ofReal (stdGaussPdf z)) = f 0 := by
      have h_z :
          (fun z : ℝ => f (Real.sqrt (0 ^ 2 + 0 ^ 2) * z) * ENNReal.ofReal (stdGaussPdf z)) =
            fun z => f 0 * ENNReal.ofReal (stdGaussPdf z) := by
        ext z
        simp
      rw [h_z, lintegral_const_mul (f 0) measurable_ofReal_stdGaussPdf,
        lintegral_stdGaussPdf_eq_one, mul_one]
    rw [h_lhs, h_rhs]
  · have hsum_pos : 0 < a ^ 2 + b ^ 2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg a) (sq_nonneg b)) (Ne.symm hab)
    let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hsum_pos.le
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j =>
        if i = 0 then (if j = 0 then a / R else -b / R)
        else (if j = 0 then b / R else a / R)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hM_det : M.det = 1 := by
      rw [Matrix.det_fin_two]
      simp only [M, Matrix.of_apply, ite_true, ite_eq_right h10]
      calc (a / R) * (a / R) - (-b / R) * (b / R)
          = (a ^ 2 + b ^ 2) / R ^ 2 := by ring
        _ = R ^ 2 / R ^ 2 := by rw [hR_sq]
        _ = 1 := div_self (pow_ne_zero 2 hR_ne)
    have hM_det_ne : M.det ≠ 0 := by
      rw [hM_det]
      exact one_ne_zero
    have hT_pi_map :
        Measure.map (⇑(Matrix.toLin' M)) (volume : Measure (Fin 2 → ℝ)) =
          (volume : Measure (Fin 2 → ℝ)) := by
      rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM_det_ne, hM_det]
      simp
    have hT_pi_cont : Continuous (⇑(Matrix.toLin' M)) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum]
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (continuous_apply j)
    let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    let T : ℝ × ℝ → ℝ × ℝ := fun y => e2 ((Matrix.toLin' M) (e2.symm y))
    have he2 : MeasurePreserving (⇑e2) (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
      volume_preserving_finTwoArrow ℝ
    have hT_pi :
        MeasurePreserving (⇑(Matrix.toLin' M))
          (volume : Measure (Fin 2 → ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
      ⟨hT_pi_cont.measurable, hT_pi_map⟩
    have hT_mp : MeasurePreserving T (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
      he2.comp (hT_pi.comp he2.symm)
    have hT1 : ∀ y : ℝ × ℝ, (T y).1 = (a / R) * y.1 + (-b / R) * y.2 := by
      intro y
      simp only [T, e2, MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.finTwoArrow_symm_apply,
        Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Fin.cons_zero,
        Fin.cons_one, M, Matrix.of_apply, ite_true, ite_eq_right h10]
    have hT2 : ∀ y : ℝ × ℝ, (T y).2 = (b / R) * y.1 + (a / R) * y.2 := by
      intro y
      simp only [T, e2, MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.finTwoArrow_symm_apply,
        Matrix.toLin'_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, Fin.cons_zero,
        Fin.cons_one, M, Matrix.of_apply, ite_true, ite_eq_right h10]
    let G : ℝ × ℝ → ENNReal := fun p =>
      f (a * p.1 + b * p.2) * ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2)
    have hG_meas : Measurable G :=
      (hf.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_stdGaussPdf.comp measurable_fst).mul
            (measurable_stdGaussPdf.comp measurable_snd)))
    let H : ℝ × ℝ → ENNReal := fun y =>
      f (R * y.1) * (ENNReal.ofReal (stdGaussPdf y.1) * ENNReal.ofReal (stdGaussPdf y.2))
    have hH_meas : Measurable H :=
      (hf.comp (measurable_const.mul measurable_fst)).mul
        ((ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd)))
    have h_GT : ∀ y : ℝ × ℝ, G (T y) = H y := by
      intro y
      dsimp [G, H]
      have h_lin : a * (T y).1 + b * (T y).2 = R * y.1 := by
        calc a * (T y).1 + b * (T y).2
            = a * ((a / R) * y.1 + (-b / R) * y.2) + b * ((b / R) * y.1 + (a / R) * y.2) := by
              rw [hT1, hT2]
          _ = ((a ^ 2 + b ^ 2) / R) * y.1 := by ring
          _ = (R ^ 2 / R) * y.1 := by rw [hR_sq]
          _ = R * y.1 := by field_simp
      have h_norm_sq : (T y).1 ^ 2 + (T y).2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
        calc (T y).1 ^ 2 + (T y).2 ^ 2
            = ((a / R) * y.1 + (-b / R) * y.2) ^ 2 + ((b / R) * y.1 + (a / R) * y.2) ^ 2 := by
              rw [hT1, hT2]
          _ = ((a ^ 2 + b ^ 2) / R ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by ring
          _ = (R ^ 2 / R ^ 2) * (y.1 ^ 2 + y.2 ^ 2) := by rw [hR_sq]
          _ = y.1 ^ 2 + y.2 ^ 2 := by rw [div_self (pow_ne_zero 2 hR_ne), one_mul]
      have h_pdf : stdGaussPdf (T y).1 * stdGaussPdf (T y).2 = stdGaussPdf y.1 * stdGaussPdf y.2 := by
        unfold stdGaussPdf
        have h_exp : Real.exp (-(T y).1 ^ 2 / 2) * Real.exp (-(T y).2 ^ 2 / 2) =
            Real.exp (-y.1 ^ 2 / 2) * Real.exp (-y.2 ^ 2 / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          have h_neg : -((T y).1 ^ 2 + (T y).2 ^ 2) / 2 = -(y.1 ^ 2 + y.2 ^ 2) / 2 := by
            rw [h_norm_sq]
          linarith
        calc (Real.exp (-(T y).1 ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-(T y).2 ^ 2 / 2) / Real.sqrt (2 * Real.pi))
            = (Real.exp (-(T y).1 ^ 2 / 2) * Real.exp (-(T y).2 ^ 2 / 2)) /
                (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by ring
          _ = (Real.exp (-y.1 ^ 2 / 2) * Real.exp (-y.2 ^ 2 / 2)) /
                (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) := by rw [h_exp]
          _ = (Real.exp (-y.1 ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
                (Real.exp (-y.2 ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := by ring
      rw [h_lin, h_pdf, ENNReal.ofReal_mul (stdGaussPdf_nonneg y.1)]
    calc ∫⁻ p : ℝ × ℝ, G p
        = ∫⁻ y : ℝ × ℝ, G (T y) := by
          rw [← lintegral_map hG_meas hT_mp.measurable, hT_mp.map_eq]
      _ = ∫⁻ y : ℝ × ℝ, H y := lintegral_congr h_GT
      _ = ∫⁻ y₁ : ℝ, ∫⁻ y₂ : ℝ, H (y₁, y₂) :=
          lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) H hH_meas.aemeasurable
      _ = ∫⁻ z : ℝ, f (R * z) * ENNReal.ofReal (stdGaussPdf z) := by
          refine lintegral_congr fun z => ?_
          have h_split :
              (fun y₂ : ℝ => H (z, y₂)) =
                fun y₂ => (f (R * z) * ENNReal.ofReal (stdGaussPdf z)) *
                  ENNReal.ofReal (stdGaussPdf y₂) := by
            ext y₂
            dsimp [H]
            rw [mul_assoc]
          rw [h_split, lintegral_const_mul (f (R * z) * ENNReal.ofReal (stdGaussPdf z))
            measurable_ofReal_stdGaussPdf, lintegral_stdGaussPdf_eq_one, mul_one]

lemma lintegral_prodStdGauss_eucDot {d : ℕ} (c : Fin d → ℝ) {h : ℝ → ENNReal}
    (hh : Measurable h) :
    ∫⁻ g : Fin d → ℝ, h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g) =
      ∫⁻ z : ℝ, h (Real.sqrt (eucSq c) * z) * ENNReal.ofReal (stdGaussPdf z) := by
  induction d generalizing h with
  | zero =>
    have h_lhs :
        (∫⁻ g : Fin 0 → ℝ, h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g)) = h 0 := by
      have h_eq :
          (fun g : Fin 0 → ℝ => h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g)) =
            fun _ => h 0 := by
        ext g
        simp [eucDot, prodStdGaussPdf]
      rw [h_eq, lintegral_const, volume_pi, Measure.pi_empty_univ, mul_one]
    have h_rhs :
        (∫⁻ z : ℝ, h (Real.sqrt (eucSq c) * z) * ENNReal.ofReal (stdGaussPdf z)) = h 0 := by
      have h_eq :
          (fun z : ℝ => h (Real.sqrt (eucSq c) * z) * ENNReal.ofReal (stdGaussPdf z)) =
            fun z => h 0 * ENNReal.ofReal (stdGaussPdf z) := by
        ext z
        simp [eucSq]
      rw [h_eq, lintegral_const_mul (h 0) measurable_ofReal_stdGaussPdf,
        lintegral_stdGaussPdf_eq_one, mul_one]
    rw [h_lhs, h_rhs]
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_symm :
        MeasurePreserving (⇑e.symm)
          (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    have h_lhs_meas : Measurable (fun g : Fin (d + 1) → ℝ =>
        h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g)) :=
      (hh.comp (continuous_eucDot_right c).measurable).mul
        (ENNReal.measurable_ofReal.comp measurable_prodStdGaussPdf)
    let F : ℝ × (Fin d → ℝ) → ENNReal := fun p =>
      h (c 0 * p.1 + eucDot (Fin.tail c) p.2) *
        (ENNReal.ofReal (stdGaussPdf p.1) * ENNReal.ofReal (prodStdGaussPdf p.2))
    have hF_meas : Measurable F :=
      (hh.comp ((measurable_const.mul measurable_fst).add
        ((continuous_eucDot_right (Fin.tail c)).measurable.comp measurable_snd))).mul
        ((ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (measurable_prodStdGaussPdf.comp measurable_snd)))
    let G : ℝ × ℝ → ENNReal := fun p =>
      h (c 0 * p.1 + Real.sqrt (eucSq (Fin.tail c)) * p.2) *
        ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2)
    have hG_meas : Measurable G :=
      (hh.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_stdGaussPdf.comp measurable_fst).mul
            (measurable_stdGaussPdf.comp measurable_snd)))
    have h_step1 :
        (∫⁻ g : Fin (d + 1) → ℝ, h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g)) =
          ∫⁻ g₀ : ℝ,
            (∫⁻ g' : Fin d → ℝ,
              h (c 0 * g₀ + eucDot (Fin.tail c) g') * ENNReal.ofReal (prodStdGaussPdf g')) *
              ENNReal.ofReal (stdGaussPdf g₀) := by
      calc (∫⁻ g : Fin (d + 1) → ℝ, h (eucDot c g) * ENNReal.ofReal (prodStdGaussPdf g))
          = ∫⁻ p : ℝ × (Fin d → ℝ),
              h (eucDot c (e.symm p)) * ENNReal.ofReal (prodStdGaussPdf (e.symm p)) := by
            rw [← he_symm.map_eq, lintegral_map h_lhs_meas he_symm.measurable]
        _ = ∫⁻ p : ℝ × (Fin d → ℝ), F p := by
            refine lintegral_congr fun p => ?_
            dsimp [F]
            rw [piFinSuccAbove_zero_symm_apply, eucDot_cons, prodStdGaussPdf_cons,
              ENNReal.ofReal_mul (stdGaussPdf_nonneg p.1)]
        _ = ∫⁻ g₀ : ℝ, ∫⁻ g' : Fin d → ℝ, F (g₀, g') :=
            lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Fin d → ℝ)))
              F hF_meas.aemeasurable
        _ = ∫⁻ g₀ : ℝ,
              (∫⁻ g' : Fin d → ℝ,
                h (c 0 * g₀ + eucDot (Fin.tail c) g') * ENNReal.ofReal (prodStdGaussPdf g')) *
                ENNReal.ofReal (stdGaussPdf g₀) := by
            refine lintegral_congr fun g₀ => ?_
            have h_g'_meas : Measurable (fun g' : Fin d → ℝ =>
                h (c 0 * g₀ + eucDot (Fin.tail c) g') * ENNReal.ofReal (prodStdGaussPdf g')) :=
              (hh.comp (measurable_const.add (continuous_eucDot_right (Fin.tail c)).measurable)).mul
                (ENNReal.measurable_ofReal.comp measurable_prodStdGaussPdf)
            rw [← lintegral_mul_const (ENNReal.ofReal (stdGaussPdf g₀)) h_g'_meas]
            refine lintegral_congr fun g' => ?_
            dsimp [F]
            rw [mul_assoc, mul_comm (ENNReal.ofReal (prodStdGaussPdf g')) _]
    have h_step2 :
        (∫⁻ g₀ : ℝ,
          (∫⁻ g' : Fin d → ℝ,
            h (c 0 * g₀ + eucDot (Fin.tail c) g') * ENNReal.ofReal (prodStdGaussPdf g')) *
            ENNReal.ofReal (stdGaussPdf g₀)) =
          ∫⁻ g₀ : ℝ,
            (∫⁻ z : ℝ,
              h (c 0 * g₀ + Real.sqrt (eucSq (Fin.tail c)) * z) * ENNReal.ofReal (stdGaussPdf z)) *
              ENNReal.ofReal (stdGaussPdf g₀) := by
      refine lintegral_congr fun g₀ => ?_
      congr 1
      have hg₀_meas : Measurable (fun x : ℝ => h (c 0 * g₀ + x)) :=
        hh.comp (continuous_const.add continuous_id).measurable
      exact ih (Fin.tail c) hg₀_meas
    have h_step3 :
        (∫⁻ g₀ : ℝ,
          (∫⁻ z : ℝ,
            h (c 0 * g₀ + Real.sqrt (eucSq (Fin.tail c)) * z) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (stdGaussPdf g₀)) =
          ∫⁻ p : ℝ × ℝ, G p := by
      have h_in : ∀ g₀ : ℝ,
          (∫⁻ z : ℝ,
            h (c 0 * g₀ + Real.sqrt (eucSq (Fin.tail c)) * z) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (stdGaussPdf g₀) = ∫⁻ z : ℝ, G (g₀, z) := by
        intro g₀
        have h_z_meas : Measurable (fun z : ℝ =>
            h (c 0 * g₀ + Real.sqrt (eucSq (Fin.tail c)) * z) * ENNReal.ofReal (stdGaussPdf z)) :=
          (hh.comp ((continuous_const.add (continuous_const.mul continuous_id)).measurable)).mul
            (ENNReal.measurable_ofReal.comp measurable_stdGaussPdf)
        rw [← lintegral_mul_const (ENNReal.ofReal (stdGaussPdf g₀)) h_z_meas]
        refine lintegral_congr fun z => ?_
        dsimp [G]
        rw [mul_assoc, mul_comm (ENNReal.ofReal (stdGaussPdf z)) (ENNReal.ofReal (stdGaussPdf g₀)),
          ← ENNReal.ofReal_mul (stdGaussPdf_nonneg g₀)]
      simp_rw [h_in]
      exact (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        G hG_meas.aemeasurable).symm
    rw [h_step1, h_step2, h_step3,
      lintegral_gaussian_2d_linear (c 0) (Real.sqrt (eucSq (Fin.tail c))) hh]
    congr 1
    ext z
    rw [Real.sq_sqrt (eucSq_nonneg (Fin.tail c)), ← eucSq_succ]

lemma lintegral_prodTanCosine_eq_chi2_gauss {d : ℕ} (w : Fin d → ℝ) {h : ℝ → ENNReal}
    (hh : Measurable h) :
    ∫⁻ t : Fin d → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t) =
      ∫⁻ u in posOrthant d,
        (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) *
          ENNReal.ofReal (prodChi2_3Pdf u) := by
  induction d generalizing h with
  | zero =>
    have h_lhs :
        (∫⁻ t : Fin 0 → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) = h 0 := by
      have h_eq :
          (fun t : Fin 0 → ℝ => h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) =
            fun _ => h 0 := by
        ext t
        simp [eucDot, prodTanCosinePdf]
      rw [h_eq, lintegral_const, volume_pi, Measure.pi_empty_univ, mul_one]
    have h_rhs :
        (∫⁻ u in posOrthant 0,
          (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (prodChi2_3Pdf u)) = h 0 := by
      have h_orth0 : posOrthant 0 = Set.univ := by
        ext u
        simp [posOrthant]
      have h_eq :
          (fun u : Fin 0 → ℝ =>
            (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) *
              ENNReal.ofReal (prodChi2_3Pdf u)) = fun _ => h 0 := by
        ext u
        have h_in :
            (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) = h 0 := by
          have h_z :
              (fun z : ℝ => h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) =
                fun z => h 0 * ENNReal.ofReal (stdGaussPdf z) := by
            ext z
            simp [scaleVar]
          rw [h_z, lintegral_const_mul (h 0) measurable_ofReal_stdGaussPdf,
            lintegral_stdGaussPdf_eq_one, mul_one]
        rw [h_in]
        simp [prodChi2_3Pdf]
      rw [h_orth0, setLIntegral_univ, h_eq, lintegral_const, volume_pi, Measure.pi_empty_univ,
        mul_one]
    rw [h_lhs, h_rhs]
  | succ d ih =>
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_symm :
        MeasurePreserving (⇑e.symm)
          (volume : Measure (ℝ × (Fin d → ℝ))) (volume : Measure (Fin (d + 1) → ℝ)) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    let μ_pos : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let ν_pos : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d)
    have he_orth_symm :
        MeasurePreserving (⇑e.symm) (μ_pos.prod ν_pos)
          ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1))) :=
      (measurePreserving_piFinSuccAbove_posOrthant d).symm
    have h_lhs_meas : Measurable (fun t : Fin (d + 1) → ℝ =>
        h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) :=
      (hh.comp (continuous_eucDot_right w).measurable).mul
        (ENNReal.measurable_ofReal.comp measurable_prodTanCosinePdf)
    let F₁ : ℝ × (Fin d → ℝ) → ENNReal := fun p =>
      h (w 0 * p.1 + eucDot (Fin.tail w) p.2) *
        (ENNReal.ofReal (tanCosinePdf p.1) * ENNReal.ofReal (prodTanCosinePdf p.2))
    have hF₁_meas : Measurable F₁ :=
      (hh.comp ((measurable_const.mul measurable_fst).add
        ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_snd))).mul
        ((ENNReal.measurable_ofReal.comp (measurable_tanCosinePdf.comp measurable_fst)).mul
          (ENNReal.measurable_ofReal.comp (measurable_prodTanCosinePdf.comp measurable_snd)))
    have h_step1 :
        (∫⁻ t : Fin (d + 1) → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t)) =
          ∫⁻ t' : Fin d → ℝ,
            (∫⁻ t₀ : ℝ,
              h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (tanCosinePdf t₀)) *
              ENNReal.ofReal (prodTanCosinePdf t') := by
      calc (∫⁻ t : Fin (d + 1) → ℝ, h (eucDot w t) * ENNReal.ofReal (prodTanCosinePdf t))
          = ∫⁻ p : ℝ × (Fin d → ℝ),
              h (eucDot w (e.symm p)) * ENNReal.ofReal (prodTanCosinePdf (e.symm p)) := by
            rw [← he_symm.map_eq, lintegral_map h_lhs_meas he_symm.measurable]
        _ = ∫⁻ p : ℝ × (Fin d → ℝ), F₁ p := by
            refine lintegral_congr fun p => ?_
            dsimp [F₁]
            rw [piFinSuccAbove_zero_symm_apply, eucDot_cons, prodTanCosinePdf_cons,
              ENNReal.ofReal_mul (tanCosinePdf_nonneg p.1)]
        _ = ∫⁻ t' : Fin d → ℝ, ∫⁻ t₀ : ℝ, F₁ (t₀, t') :=
            lintegral_prod_symm (μ := (volume : Measure ℝ))
              (ν := (volume : Measure (Fin d → ℝ))) F₁ hF₁_meas.aemeasurable
        _ = ∫⁻ t' : Fin d → ℝ,
              (∫⁻ t₀ : ℝ,
                h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (tanCosinePdf t₀)) *
                ENNReal.ofReal (prodTanCosinePdf t') := by
            refine lintegral_congr fun t' => ?_
            have h_in_meas : Measurable (fun t₀ : ℝ =>
                h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (tanCosinePdf t₀)) :=
              (hh.comp ((continuous_const.mul continuous_id).add continuous_const).measurable).mul
                (ENNReal.measurable_ofReal.comp measurable_tanCosinePdf)
            rw [← lintegral_mul_const (ENNReal.ofReal (prodTanCosinePdf t')) h_in_meas]
            refine lintegral_congr fun t₀ => ?_
            dsimp [F₁]
            rw [mul_assoc, mul_comm (ENNReal.ofReal (tanCosinePdf t₀)) _, ← mul_assoc]
    have h_step2 :
        (∫⁻ t' : Fin d → ℝ,
          (∫⁻ t₀ : ℝ,
            h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (tanCosinePdf t₀)) *
            ENNReal.ofReal (prodTanCosinePdf t')) =
          ∫⁻ u₀ in Set.Ioi (0 : ℝ),
            (∫⁻ g₀ : ℝ,
              (∫⁻ t' : Fin d → ℝ,
                h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                  ENNReal.ofReal (prodTanCosinePdf t')) *
                ENNReal.ofReal (stdGaussPdf g₀)) *
              ENNReal.ofReal (chi2_3Pdf u₀) := by
      let K₁ : (Fin d → ℝ) × (ℝ × ℝ) → ENNReal := fun q =>
        h (w 0 * (q.2.2 / Real.sqrt q.2.1) + eucDot (Fin.tail w) q.1) *
          ENNReal.ofReal (stdGaussPdf q.2.2)
      have hK₁_meas : Measurable K₁ :=
        (hh.comp ((measurable_const.mul
          ((measurable_snd.comp measurable_snd).div
            (Real.continuous_sqrt.measurable.comp (measurable_fst.comp measurable_snd)))).add
          ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_fst))).mul
          (ENNReal.measurable_ofReal.comp
            (measurable_stdGaussPdf.comp (measurable_snd.comp measurable_snd)))
      let F₂ : (Fin d → ℝ) × (ℝ × ℝ) → ENNReal := fun q =>
        K₁ q * ENNReal.ofReal (chi2_3Pdf q.2.1) * ENNReal.ofReal (prodTanCosinePdf q.1)
      have hF₂_meas : Measurable F₂ :=
        (hK₁_meas.mul (ENNReal.measurable_ofReal.comp
          (measurable_chi2_3Pdf.comp (measurable_fst.comp measurable_snd)))).mul
          (ENNReal.measurable_ofReal.comp (measurable_prodTanCosinePdf.comp measurable_fst))
      have hF₂_swap : Measurable (fun r : (ℝ × ℝ) × (Fin d → ℝ) => F₂ (r.2, r.1)) :=
        hF₂_meas.comp MeasurableEquiv.prodComm.measurable
      have h_in1 :
          (∫⁻ t' : Fin d → ℝ,
            (∫⁻ t₀ : ℝ,
              h (w 0 * t₀ + eucDot (Fin.tail w) t') * ENNReal.ofReal (tanCosinePdf t₀)) *
              ENNReal.ofReal (prodTanCosinePdf t')) =
            ∫⁻ t' : Fin d → ℝ, ∫⁻ p : ℝ × ℝ, F₂ (t', p) ∂(μ_pos.prod volume) := by
        refine lintegral_congr fun t' => ?_
        have ht₀_meas : Measurable (fun t₀ : ℝ => h (w 0 * t₀ + eucDot (Fin.tail w) t')) :=
          hh.comp ((continuous_const.mul continuous_id).add continuous_const).measurable
        rw [lintegral_tanCosine_eq_mixture ht₀_meas]
        have h_u₀_meas : Measurable (fun u₀ : ℝ =>
            (∫⁻ g₀ : ℝ,
              h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (stdGaussPdf g₀)) *
              ENNReal.ofReal (chi2_3Pdf u₀)) := by
          have h_ug_meas : Measurable (fun p : ℝ × ℝ =>
              h (w 0 * (p.2 / Real.sqrt p.1) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (stdGaussPdf p.2)) :=
            (hh.comp ((measurable_const.mul
              (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).add
              measurable_const)).mul
              (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
          exact (Measurable.lintegral_prod_right' h_ug_meas).mul
            (ENNReal.measurable_ofReal.comp measurable_chi2_3Pdf)
        rw [← lintegral_mul_const (ENNReal.ofReal (prodTanCosinePdf t')) h_u₀_meas]
        have h_in2 :
            (∫⁻ u₀ in Set.Ioi (0 : ℝ),
              (∫⁻ g₀ : ℝ,
                h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                  ENNReal.ofReal (stdGaussPdf g₀)) *
                ENNReal.ofReal (chi2_3Pdf u₀) *
                ENNReal.ofReal (prodTanCosinePdf t')) =
              ∫⁻ u₀ in Set.Ioi (0 : ℝ), ∫⁻ g₀ : ℝ, F₂ (t', (u₀, g₀)) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u₀ _ => ?_
          have h_g_meas : Measurable (fun g₀ : ℝ =>
              h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (stdGaussPdf g₀)) :=
            (hh.comp ((measurable_const.mul (measurable_id.div measurable_const)).add
              measurable_const)).mul
              (ENNReal.measurable_ofReal.comp measurable_stdGaussPdf)
          have h_g_chi_meas : Measurable (fun g₀ : ℝ =>
              h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (stdGaussPdf g₀) * ENNReal.ofReal (chi2_3Pdf u₀)) :=
            h_g_meas.mul measurable_const
          rw [← lintegral_mul_const (ENNReal.ofReal (chi2_3Pdf u₀)) h_g_meas,
            ← lintegral_mul_const (ENNReal.ofReal (prodTanCosinePdf t')) h_g_chi_meas]
        rw [h_in2]
        have hF₂_t'_meas : Measurable (fun p : ℝ × ℝ => F₂ (t', p)) := by
          have hK₁_t' : Measurable (fun p : ℝ × ℝ => K₁ (t', p)) := by
            dsimp only [K₁]
            exact (hh.comp ((measurable_const.mul
              (measurable_snd.div (Real.continuous_sqrt.measurable.comp measurable_fst))).add
              measurable_const)).mul
              (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
          dsimp only [F₂]
          exact (hK₁_t'.mul (ENNReal.measurable_ofReal.comp
            (measurable_chi2_3Pdf.comp measurable_fst))).mul measurable_const
        exact (lintegral_prod (μ := μ_pos) (ν := (volume : Measure ℝ))
          (fun p : ℝ × ℝ => F₂ (t', p)) hF₂_t'_meas.aemeasurable).symm
      have h_swap :
          (∫⁻ t' : Fin d → ℝ, ∫⁻ p : ℝ × ℝ, F₂ (t', p) ∂(μ_pos.prod volume)) =
            ∫⁻ p : ℝ × ℝ, (∫⁻ t' : Fin d → ℝ, F₂ (t', p)) ∂(μ_pos.prod volume) := by
        calc (∫⁻ t' : Fin d → ℝ, ∫⁻ p : ℝ × ℝ, F₂ (t', p) ∂(μ_pos.prod volume))
            = ∫⁻ q : (Fin d → ℝ) × (ℝ × ℝ), F₂ q ∂((volume : Measure (Fin d → ℝ)).prod (μ_pos.prod volume)) :=
              (lintegral_prod (μ := (volume : Measure (Fin d → ℝ))) (ν := μ_pos.prod volume)
                F₂ hF₂_meas.aemeasurable).symm
          _ = ∫⁻ p : ℝ × ℝ, (∫⁻ t' : Fin d → ℝ, F₂ (t', p)) ∂(μ_pos.prod volume) :=
              lintegral_prod_symm (μ := (volume : Measure (Fin d → ℝ))) (ν := μ_pos.prod volume)
                F₂ hF₂_meas.aemeasurable
      have h_out :
          (∫⁻ p : ℝ × ℝ, (∫⁻ t' : Fin d → ℝ, F₂ (t', p)) ∂(μ_pos.prod volume)) =
            ∫⁻ u₀ in Set.Ioi (0 : ℝ),
              (∫⁻ g₀ : ℝ,
                (∫⁻ t' : Fin d → ℝ,
                  h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                    ENNReal.ofReal (prodTanCosinePdf t')) *
                  ENNReal.ofReal (stdGaussPdf g₀)) *
                ENNReal.ofReal (chi2_3Pdf u₀) := by
        have h_lint_t' : Measurable (fun p : ℝ × ℝ => ∫⁻ t' : Fin d → ℝ, F₂ (t', p)) :=
          Measurable.lintegral_prod_right' hF₂_swap
        rw [lintegral_prod (μ := μ_pos) (ν := (volume : Measure ℝ))
          (fun p : ℝ × ℝ => ∫⁻ t' : Fin d → ℝ, F₂ (t', p)) h_lint_t'.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u₀ _ => ?_
        have hK_meas : Measurable (fun p : ℝ × (Fin d → ℝ) =>
            h (w 0 * (p.1 / Real.sqrt u₀) + eucDot (Fin.tail w) p.2) *
              ENNReal.ofReal (prodTanCosinePdf p.2)) :=
          (hh.comp ((measurable_const.mul (measurable_fst.div measurable_const)).add
            ((continuous_eucDot_right (Fin.tail w)).measurable.comp measurable_snd))).mul
            (ENNReal.measurable_ofReal.comp (measurable_prodTanCosinePdf.comp measurable_snd))
        have h_g_meas : Measurable (fun g₀ : ℝ =>
            (∫⁻ t' : Fin d → ℝ,
              h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (prodTanCosinePdf t')) *
              ENNReal.ofReal (stdGaussPdf g₀)) :=
          (Measurable.lintegral_prod_right' hK_meas).mul
            (ENNReal.measurable_ofReal.comp measurable_stdGaussPdf)
        rw [← lintegral_mul_const (ENNReal.ofReal (chi2_3Pdf u₀)) h_g_meas]
        refine lintegral_congr fun g₀ => ?_
        have h_t'_meas : Measurable (fun t' : Fin d → ℝ =>
            h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
              ENNReal.ofReal (prodTanCosinePdf t')) :=
          (hh.comp (measurable_const.add (continuous_eucDot_right (Fin.tail w)).measurable)).mul
            (ENNReal.measurable_ofReal.comp measurable_prodTanCosinePdf)
        have h_t'_std_meas : Measurable (fun t' : Fin d → ℝ =>
            h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
              ENNReal.ofReal (prodTanCosinePdf t') * ENNReal.ofReal (stdGaussPdf g₀)) :=
          h_t'_meas.mul measurable_const
        rw [← lintegral_mul_const (ENNReal.ofReal (stdGaussPdf g₀)) h_t'_meas,
          ← lintegral_mul_const (ENNReal.ofReal (chi2_3Pdf u₀)) h_t'_std_meas]
        refine lintegral_congr fun t' => ?_
        dsimp [F₂, K₁]
        simp only [mul_assoc]
        congr 1
        rw [mul_comm (ENNReal.ofReal (prodTanCosinePdf t'))
          (ENNReal.ofReal (stdGaussPdf g₀) * ENNReal.ofReal (chi2_3Pdf u₀)), mul_assoc]
      rw [h_in1, h_swap, h_out]
    have h_step3 :
        (∫⁻ u₀ in Set.Ioi (0 : ℝ),
          (∫⁻ g₀ : ℝ,
            (∫⁻ t' : Fin d → ℝ,
              h (w 0 * (g₀ / Real.sqrt u₀) + eucDot (Fin.tail w) t') *
                ENNReal.ofReal (prodTanCosinePdf t')) *
              ENNReal.ofReal (stdGaussPdf g₀)) *
            ENNReal.ofReal (chi2_3Pdf u₀)) =
          ∫⁻ u₀ in Set.Ioi (0 : ℝ),
            (∫⁻ g₀ : ℝ,
              (∫⁻ u' in posOrthant d,
                (∫⁻ z' : ℝ,
                  h (w 0 * (g₀ / Real.sqrt u₀) + Real.sqrt (scaleVar (Fin.tail w) u') * z') *
                    ENNReal.ofReal (stdGaussPdf z')) *
                  ENNReal.ofReal (prodChi2_3Pdf u')) *
                ENNReal.ofReal (stdGaussPdf g₀)) *
              ENNReal.ofReal (chi2_3Pdf u₀) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u₀ _ => ?_
      congr 1
      refine lintegral_congr fun g₀ => ?_
      congr 1
      have hx_meas : Measurable (fun x : ℝ => h (w 0 * (g₀ / Real.sqrt u₀) + x)) :=
        hh.comp (continuous_const.add continuous_id).measurable
      exact ih (Fin.tail w) hx_meas
    have h_step4 :
        (∫⁻ u₀ in Set.Ioi (0 : ℝ),
          (∫⁻ g₀ : ℝ,
            (∫⁻ u' in posOrthant d,
              (∫⁻ z' : ℝ,
                h (w 0 * (g₀ / Real.sqrt u₀) + Real.sqrt (scaleVar (Fin.tail w) u') * z') *
                  ENNReal.ofReal (stdGaussPdf z')) *
                ENNReal.ofReal (prodChi2_3Pdf u')) *
              ENNReal.ofReal (stdGaussPdf g₀)) *
            ENNReal.ofReal (chi2_3Pdf u₀)) =
          ∫⁻ u₀ in Set.Ioi (0 : ℝ),
            ∫⁻ u' in posOrthant d,
              (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
                ENNReal.ofReal (prodChi2_3Pdf (Fin.cons u₀ u')) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun u₀ hu₀ => ?_
      have hu₀_pos : 0 < u₀ := hu₀
      let K₃ : (ℝ × (Fin d → ℝ)) × ℝ → ENNReal := fun r =>
        h (w 0 * (r.1.1 / Real.sqrt u₀) + Real.sqrt (scaleVar (Fin.tail w) r.1.2) * r.2) *
          ENNReal.ofReal (stdGaussPdf r.2)
      have hK₃_meas : Measurable K₃ :=
        (hh.comp ((measurable_const.mul ((measurable_fst.comp measurable_fst).div measurable_const)).add
          ((Real.continuous_sqrt.measurable.comp
            ((measurable_scaleVar (Fin.tail w)).comp (measurable_snd.comp measurable_fst))).mul
            measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
      let F₃ : ℝ × (Fin d → ℝ) → ENNReal := fun p =>
        (∫⁻ z' : ℝ, K₃ (p, z')) * ENNReal.ofReal (prodChi2_3Pdf p.2) * ENNReal.ofReal (stdGaussPdf p.1)
      have hF₃_meas : Measurable F₃ :=
        ((Measurable.lintegral_prod_right' hK₃_meas).mul
          (ENNReal.measurable_ofReal.comp (measurable_prodChi2_3Pdf.comp measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_fst))
      have h_swap_g_u :
          (∫⁻ g₀ : ℝ,
            (∫⁻ u' in posOrthant d,
              (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (prodChi2_3Pdf u')) *
              ENNReal.ofReal (stdGaussPdf g₀)) =
            ∫⁻ u' in posOrthant d,
              (∫⁻ g₀ : ℝ,
                (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀)) *
                ENNReal.ofReal (prodChi2_3Pdf u') := by
        calc (∫⁻ g₀ : ℝ,
              (∫⁻ u' in posOrthant d,
                (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (prodChi2_3Pdf u')) *
                ENNReal.ofReal (stdGaussPdf g₀))
            = ∫⁻ g₀ : ℝ, ∫⁻ u' in posOrthant d, F₃ (g₀, u') := by
              refine lintegral_congr fun g₀ => ?_
              have hK₃_g : Measurable (fun q : (Fin d → ℝ) × ℝ =>
                  h (w 0 * (g₀ / Real.sqrt u₀) + Real.sqrt (scaleVar (Fin.tail w) q.1) * q.2) *
                    ENNReal.ofReal (stdGaussPdf q.2)) :=
                (hh.comp (measurable_const.add
                  ((Real.continuous_sqrt.measurable.comp
                    ((measurable_scaleVar (Fin.tail w)).comp measurable_fst)).mul
                    measurable_snd))).mul
                  (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
              have h_u'_meas : Measurable (fun u' : Fin d → ℝ =>
                  (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (prodChi2_3Pdf u')) :=
                (Measurable.lintegral_prod_right' hK₃_g).mul
                  (ENNReal.measurable_ofReal.comp measurable_prodChi2_3Pdf)
              rw [← lintegral_mul_const (ENNReal.ofReal (stdGaussPdf g₀)) h_u'_meas]
          _ = ∫⁻ p : ℝ × (Fin d → ℝ), F₃ p ∂((volume : Measure ℝ).prod ν_pos) :=
              (lintegral_prod (μ := (volume : Measure ℝ)) (ν := ν_pos) F₃ hF₃_meas.aemeasurable).symm
          _ = ∫⁻ u' in posOrthant d, ∫⁻ g₀ : ℝ, F₃ (g₀, u') :=
              lintegral_prod_symm (μ := (volume : Measure ℝ)) (ν := ν_pos) F₃ hF₃_meas.aemeasurable
          _ = ∫⁻ u' in posOrthant d,
                (∫⁻ g₀ : ℝ,
                  (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀)) *
                  ENNReal.ofReal (prodChi2_3Pdf u') := by
              refine setLIntegral_congr_fun (measurableSet_posOrthant d) fun u' _ => ?_
              have hK₃_u' : Measurable (fun q : ℝ × ℝ =>
                  h (w 0 * (q.1 / Real.sqrt u₀) + Real.sqrt (scaleVar (Fin.tail w) u') * q.2) *
                    ENNReal.ofReal (stdGaussPdf q.2)) :=
                (hh.comp ((measurable_const.mul (measurable_fst.div measurable_const)).add
                  (measurable_const.mul measurable_snd))).mul
                  (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
              have h_g₀_meas : Measurable (fun g₀ : ℝ =>
                  (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀)) :=
                (Measurable.lintegral_prod_right' hK₃_u').mul
                  (ENNReal.measurable_ofReal.comp measurable_stdGaussPdf)
              rw [← lintegral_mul_const (ENNReal.ofReal (prodChi2_3Pdf u')) h_g₀_meas]
              refine lintegral_congr fun g₀ => ?_
              dsimp [F₃]
              rw [mul_right_comm]
      have h_2d :
          (∫⁻ u' in posOrthant d,
            (∫⁻ g₀ : ℝ,
              (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀)) *
              ENNReal.ofReal (prodChi2_3Pdf u')) =
            ∫⁻ u' in posOrthant d,
              (∫⁻ z : ℝ,
                h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
                ENNReal.ofReal (prodChi2_3Pdf u') := by
        refine setLIntegral_congr_fun (measurableSet_posOrthant d) fun u' hu' => ?_
        congr 1
        let H₃ : ℝ × ℝ → ENNReal := fun p =>
          h ((w 0 / Real.sqrt u₀) * p.1 + Real.sqrt (scaleVar (Fin.tail w) u') * p.2) *
            ENNReal.ofReal (stdGaussPdf p.1 * stdGaussPdf p.2)
        have hH₃_meas : Measurable H₃ :=
          (hh.comp ((measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd))).mul
            (ENNReal.measurable_ofReal.comp
              ((measurable_stdGaussPdf.comp measurable_fst).mul
                (measurable_stdGaussPdf.comp measurable_snd)))
        have h_to_H₃ :
            (∫⁻ g₀ : ℝ,
              (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀)) =
              ∫⁻ p : ℝ × ℝ, H₃ p := by
          have h_in : ∀ g₀ : ℝ,
              (∫⁻ z' : ℝ, K₃ ((g₀, u'), z')) * ENNReal.ofReal (stdGaussPdf g₀) =
                ∫⁻ z' : ℝ, H₃ (g₀, z') := by
            intro g₀
            have hz'_meas : Measurable (fun z' : ℝ => K₃ ((g₀, u'), z')) := by
              dsimp only [K₃]
              exact (hh.comp (measurable_const.add (measurable_const.mul measurable_id))).mul
                (ENNReal.measurable_ofReal.comp measurable_stdGaussPdf)
            rw [← lintegral_mul_const (ENNReal.ofReal (stdGaussPdf g₀)) hz'_meas]
            refine lintegral_congr fun z' => ?_
            dsimp [K₃, H₃]
            have hw0 : w 0 * (g₀ / Real.sqrt u₀) = w 0 / Real.sqrt u₀ * g₀ := by ring
            rw [hw0, mul_assoc, mul_comm (ENNReal.ofReal (stdGaussPdf z')) (ENNReal.ofReal (stdGaussPdf g₀)),
              ← ENNReal.ofReal_mul (stdGaussPdf_nonneg g₀)]
          simp_rw [h_in]
          exact (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
            H₃ hH₃_meas.aemeasurable).symm
        rw [h_to_H₃, lintegral_gaussian_2d_linear (w 0 / Real.sqrt u₀)
          (Real.sqrt (scaleVar (Fin.tail w) u')) hh]
        congr 1
        ext z
        have h_sq :
            (w 0 / Real.sqrt u₀) ^ 2 + (Real.sqrt (scaleVar (Fin.tail w) u')) ^ 2 =
              scaleVar w (Fin.cons u₀ u') := by
          rw [div_pow, Real.sq_sqrt hu₀_pos.le, Real.sq_sqrt (scaleVar_nonneg (Fin.tail w) hu'),
            ← scaleVar_cons]
        rw [h_sq]
      rw [h_swap_g_u, h_2d]
      have hK₄_meas : Measurable (fun q : (Fin d → ℝ) × ℝ =>
          h (Real.sqrt ((w 0) ^ 2 / u₀ + scaleVar (Fin.tail w) q.1) * q.2) *
            ENNReal.ofReal (stdGaussPdf q.2)) :=
        (hh.comp ((Real.continuous_sqrt.measurable.comp
          (measurable_const.add ((measurable_scaleVar (Fin.tail w)).comp measurable_fst))).mul
          measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
      have h_u'_meas : Measurable (fun u' : Fin d → ℝ =>
          (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (prodChi2_3Pdf u')) := by
        have h_eq_fn :
            (fun u' : Fin d → ℝ =>
              (∫⁻ z : ℝ,
                h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
                ENNReal.ofReal (prodChi2_3Pdf u')) =
              fun u' =>
                (∫⁻ z : ℝ,
                  h (Real.sqrt ((w 0) ^ 2 / u₀ + scaleVar (Fin.tail w) u') * z) *
                    ENNReal.ofReal (stdGaussPdf z)) *
                  ENNReal.ofReal (prodChi2_3Pdf u') := by
          ext u'
          congr 1
          refine lintegral_congr fun z => ?_
          rw [scaleVar_cons]
        rw [h_eq_fn]
        exact (Measurable.lintegral_prod_right' hK₄_meas).mul
          (ENNReal.measurable_ofReal.comp measurable_prodChi2_3Pdf)
      rw [← lintegral_mul_const (ENNReal.ofReal (chi2_3Pdf u₀)) h_u'_meas]
      refine setLIntegral_congr_fun (measurableSet_posOrthant d) fun u' _ => ?_
      rw [mul_assoc, ← ENNReal.ofReal_mul (prodChi2_3Pdf_nonneg u'),
        mul_comm (prodChi2_3Pdf u') (chi2_3Pdf u₀), ← prodChi2_3Pdf_cons]
    have h_step5 :
        (∫⁻ u₀ in Set.Ioi (0 : ℝ),
          ∫⁻ u' in posOrthant d,
            (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
              ENNReal.ofReal (prodChi2_3Pdf (Fin.cons u₀ u'))) =
          ∫⁻ u in posOrthant (d + 1),
            (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * ENNReal.ofReal (stdGaussPdf z)) *
              ENNReal.ofReal (prodChi2_3Pdf u) := by
      let K_out : (Fin (d + 1) → ℝ) × ℝ → ENNReal := fun q =>
        h (Real.sqrt (scaleVar w q.1) * q.2) * ENNReal.ofReal (stdGaussPdf q.2)
      have hK_out_meas : Measurable K_out :=
        (hh.comp ((Real.continuous_sqrt.measurable.comp
          ((measurable_scaleVar w).comp measurable_fst)).mul measurable_snd)).mul
          (ENNReal.measurable_ofReal.comp (measurable_stdGaussPdf.comp measurable_snd))
      let G_out : (Fin (d + 1) → ℝ) → ENNReal := fun u =>
        (∫⁻ z : ℝ, K_out (u, z)) * ENNReal.ofReal (prodChi2_3Pdf u)
      have hG_out_meas : Measurable G_out :=
        (Measurable.lintegral_prod_right' hK_out_meas).mul
          (ENNReal.measurable_ofReal.comp measurable_prodChi2_3Pdf)
      calc (∫⁻ u₀ in Set.Ioi (0 : ℝ),
            ∫⁻ u' in posOrthant d,
              (∫⁻ z : ℝ, h (Real.sqrt (scaleVar w (Fin.cons u₀ u')) * z) * ENNReal.ofReal (stdGaussPdf z)) *
                ENNReal.ofReal (prodChi2_3Pdf (Fin.cons u₀ u')))
          = ∫⁻ u₀ in Set.Ioi (0 : ℝ), ∫⁻ u' in posOrthant d, G_out (e.symm (u₀, u')) := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun u₀ _ =>
                setLIntegral_congr_fun (measurableSet_posOrthant d) fun u' _ => ?_
              dsimp [G_out, K_out]
              rw [piFinSuccAbove_zero_symm_apply]
        _ = ∫⁻ p : ℝ × (Fin d → ℝ), G_out (e.symm p) ∂(μ_pos.prod ν_pos) :=
              (lintegral_prod (μ := μ_pos) (ν := ν_pos) (fun p => G_out (e.symm p))
                (hG_out_meas.comp he_orth_symm.measurable).aemeasurable).symm
        _ = ∫⁻ u in posOrthant (d + 1), G_out u := by
              rw [← he_orth_symm.map_eq, lintegral_map hG_out_meas he_orth_symm.measurable]
    rw [h_step1, h_step2, h_step3, h_step4, h_step5]

lemma integral_prodTanCosine_eq_chi2_gauss {d : ℕ} (w : Fin d → ℝ) {h : ℝ → ℝ}
    (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_int : Integrable (fun t : Fin d → ℝ => h (eucDot w t) * prodTanCosinePdf t)) :
    ∫ t : Fin d → ℝ, h (eucDot w t) * prodTanCosinePdf t =
      ∫ u in posOrthant d,
        (∫ z : ℝ, h (Real.sqrt (scaleVar w u) * z) * stdGaussPdf z) * prodChi2_3Pdf u := by
  let ν : Measure ((Fin d → ℝ) × ℝ) :=
    ((volume : Measure (Fin d → ℝ)).restrict (posOrthant d)).prod (volume : Measure ℝ)
  let f : (Fin d → ℝ) × ℝ → ℝ := fun p =>
    h (Real.sqrt (scaleVar w p.1) * p.2) * stdGaussPdf p.2 * prodChi2_3Pdf p.1
  have hf_meas : Measurable f :=
    ((hh_meas.comp ((Real.continuous_sqrt.measurable.comp
      ((measurable_scaleVar w).comp measurable_fst)).mul measurable_snd)).mul
      (measurable_stdGaussPdf.comp measurable_snd)).mul
      (measurable_prodChi2_3Pdf.comp measurable_fst)
  have hf_nonneg : ∀ p : (Fin d → ℝ) × ℝ, 0 ≤ f p := fun p =>
    mul_nonneg (mul_nonneg (hh_nonneg _) (stdGaussPdf_nonneg _)) (prodChi2_3Pdf_nonneg _)
  have hf_nonneg_ae : 0 ≤ᵐ[ν] f := Eventually.of_forall hf_nonneg
  have h_prod_lint :
      ∫⁻ p : (Fin d → ℝ) × ℝ, ENNReal.ofReal (f p) ∂ν =
        ENNReal.ofReal (∫ t : Fin d → ℝ, h (eucDot w t) * prodTanCosinePdf t) := by
    have hh_enn_meas : Measurable (fun x : ℝ => ENNReal.ofReal (h x)) :=
      ENNReal.measurable_ofReal.comp hh_meas
    have h_mix := lintegral_prodTanCosine_eq_chi2_gauss w hh_enn_meas
    have h_lhs :
        (∫⁻ t : Fin d → ℝ, ENNReal.ofReal (h (eucDot w t)) * ENNReal.ofReal (prodTanCosinePdf t)) =
          ENNReal.ofReal (∫ t : Fin d → ℝ, h (eucDot w t) * prodTanCosinePdf t) := by
      have h_eq :
          (∫⁻ t : Fin d → ℝ, ENNReal.ofReal (h (eucDot w t)) * ENNReal.ofReal (prodTanCosinePdf t)) =
            ∫⁻ t : Fin d → ℝ, ENNReal.ofReal (h (eucDot w t) * prodTanCosinePdf t) :=
        lintegral_congr fun t => (ENNReal.ofReal_mul (hh_nonneg (eucDot w t))).symm
      rw [h_eq]
      exact (ofReal_integral_eq_lintegral_ofReal hh_int
        (Eventually.of_forall fun t =>
          mul_nonneg (hh_nonneg (eucDot w t)) (prodTanCosinePdf_nonneg t))).symm
    have h_rhs :
        (∫⁻ u in posOrthant d,
          (∫⁻ z : ℝ, ENNReal.ofReal (h (Real.sqrt (scaleVar w u) * z)) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (prodChi2_3Pdf u)) =
          ∫⁻ p : (Fin d → ℝ) × ℝ, ENNReal.ofReal (f p) ∂ν := by
      have h_in : ∀ u : Fin d → ℝ,
          (∫⁻ z : ℝ, ENNReal.ofReal (h (Real.sqrt (scaleVar w u) * z)) * ENNReal.ofReal (stdGaussPdf z)) *
            ENNReal.ofReal (prodChi2_3Pdf u) =
            ∫⁻ z : ℝ, ENNReal.ofReal (f (u, z)) := by
        intro u
        rw [← lintegral_mul_const' (ENNReal.ofReal (prodChi2_3Pdf u)) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z => ?_
        dsimp [f]
        rw [← ENNReal.ofReal_mul (hh_nonneg (Real.sqrt (scaleVar w u) * z)),
          ← ENNReal.ofReal_mul
            (mul_nonneg (hh_nonneg (Real.sqrt (scaleVar w u) * z)) (stdGaussPdf_nonneg z))]
      simp_rw [h_in]
      exact (lintegral_prod (μ := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d))
        (ν := (volume : Measure ℝ))
        (fun p : (Fin d → ℝ) × ℝ => ENNReal.ofReal (f p))
        (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable).symm
    rw [← h_rhs, ← h_mix, h_lhs]
  have hf_int : Integrable f ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable hf_meas.aestronglyMeasurable hf_nonneg_ae).mp ?_
    rw [h_prod_lint]
    exact ENNReal.ofReal_ne_top
  have h_ofReal_eq :
      ENNReal.ofReal (∫ t : Fin d → ℝ, h (eucDot w t) * prodTanCosinePdf t) =
        ENNReal.ofReal (∫ p : (Fin d → ℝ) × ℝ, f p ∂ν) := by
    rw [← h_prod_lint]
    exact (ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg_ae).symm
  have h_real_eq :
      ∫ t : Fin d → ℝ, h (eucDot w t) * prodTanCosinePdf t = ∫ p : (Fin d → ℝ) × ℝ, f p ∂ν :=
    (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun t => mul_nonneg (hh_nonneg (eucDot w t)) (prodTanCosinePdf_nonneg t))
      (integral_nonneg hf_nonneg)).mp h_ofReal_eq
  rw [h_real_eq, integral_prod (μ := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d))
    (ν := (volume : Measure ℝ)) f hf_int]
  exact integral_congr_ae (Eventually.of_forall fun u =>
    integral_mul_const (prodChi2_3Pdf u) (fun z : ℝ => h (Real.sqrt (scaleVar w u) * z) * stdGaussPdf z))

lemma prodChi2_3_integral_eq_one (d : ℕ) : ∫ u in posOrthant d, prodChi2_3Pdf u = 1 := by
  induction d with
  | zero =>
    have h_orth0 : posOrthant 0 = Set.univ := by
      ext u
      simp [posOrthant]
    have h_eq : (fun u : Fin 0 → ℝ => prodChi2_3Pdf u) = fun _ => 1 := by
      ext u
      simp [prodChi2_3Pdf]
    rw [h_orth0, setIntegral_univ, h_eq, integral_const, measureReal_def,
      volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one, smul_eq_mul, mul_one]
  | succ d ih =>
    let μ_pos : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let ν_pos : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d)
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_orth :
        MeasurePreserving (⇑e.symm) (μ_pos.prod ν_pos)
          ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1))) :=
      (measurePreserving_piFinSuccAbove_posOrthant d).symm
    rw [← he_orth.map_eq, integral_map_equiv]
    have h_eq :
        (fun p : ℝ × (Fin d → ℝ) => prodChi2_3Pdf (e.symm p)) =
          fun p => chi2_3Pdf p.1 * prodChi2_3Pdf p.2 := by
      ext p
      rw [piFinSuccAbove_zero_symm_apply, prodChi2_3Pdf_cons]
    rw [h_eq, integral_prod_mul (μ := μ_pos) (ν := ν_pos), chi2_3Pdf_integral_eq_one, ih, mul_one]

private lemma integrable_prodChi2_3Pdf (d : ℕ) :
    Integrable prodChi2_3Pdf ((volume : Measure (Fin d → ℝ)).restrict (posOrthant d)) :=
  integrable_of_integral_eq_one (prodChi2_3_integral_eq_one d)

lemma prodChi2_3_scaleVar_integrable {d : ℕ} (w : Fin d → ℝ) :
    IntegrableOn (fun u => scaleVar w u * prodChi2_3Pdf u) (posOrthant d) := by
  induction d with
  | zero =>
    have h_eq : (fun u : Fin 0 → ℝ => scaleVar w u * prodChi2_3Pdf u) = fun _ => 0 := by
      ext u
      simp [scaleVar]
    rw [h_eq]
    exact integrableOn_zero
  | succ d ih =>
    let μ_pos : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let ν_pos : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d)
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_orth :
        MeasurePreserving (⇑e.symm) (μ_pos.prod ν_pos)
          ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1))) :=
      (measurePreserving_piFinSuccAbove_posOrthant d).symm
    change Integrable (fun u : Fin (d + 1) → ℝ => scaleVar w u * prodChi2_3Pdf u)
      ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1)))
    rw [← he_orth.map_eq, ← integrableOn_univ, integrableOn_map_equiv,
      Set.preimage_univ, integrableOn_univ]
    have h_eq :
        ((fun u : Fin (d + 1) → ℝ => scaleVar w u * prodChi2_3Pdf u) ∘ ⇑e.symm) =
          fun p : ℝ × (Fin d → ℝ) =>
            ((w 0) ^ 2 * (p.1⁻¹ * chi2_3Pdf p.1)) * prodChi2_3Pdf p.2 +
              chi2_3Pdf p.1 * (scaleVar (Fin.tail w) p.2 * prodChi2_3Pdf p.2) := by
      ext p
      dsimp [Function.comp]
      rw [piFinSuccAbove_zero_symm_apply, scaleVar_cons, prodChi2_3Pdf_cons, div_eq_mul_inv]
      ring
    rw [h_eq]
    have h1 :
        Integrable
          (fun p : ℝ × (Fin d → ℝ) => ((w 0) ^ 2 * (p.1⁻¹ * chi2_3Pdf p.1)) * prodChi2_3Pdf p.2)
          (μ_pos.prod ν_pos) :=
      (integrable_chi2_3Pdf_inv_Ioi.const_mul ((w 0) ^ 2)).mul_prod (integrable_prodChi2_3Pdf d)
    have h2 :
        Integrable
          (fun p : ℝ × (Fin d → ℝ) =>
            chi2_3Pdf p.1 * (scaleVar (Fin.tail w) p.2 * prodChi2_3Pdf p.2))
          (μ_pos.prod ν_pos) :=
      integrable_chi2_3Pdf_Ioi.mul_prod (ih (Fin.tail w))
    exact h1.add h2

lemma prodChi2_3_scaleVar_integral {d : ℕ} (w : Fin d → ℝ) :
    ∫ u in posOrthant d, scaleVar w u * prodChi2_3Pdf u = eucSq w := by
  induction d with
  | zero =>
    have h_eq : (fun u : Fin 0 → ℝ => scaleVar w u * prodChi2_3Pdf u) = fun _ => 0 := by
      ext u
      simp [scaleVar]
    have h_sq : eucSq w = 0 := by
      simp [eucSq]
    rw [h_eq, h_sq, integral_zero]
  | succ d ih =>
    let μ_pos : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
    let ν_pos : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (posOrthant d)
    let e : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
    have he_orth :
        MeasurePreserving (⇑e.symm) (μ_pos.prod ν_pos)
          ((volume : Measure (Fin (d + 1) → ℝ)).restrict (posOrthant (d + 1))) :=
      (measurePreserving_piFinSuccAbove_posOrthant d).symm
    rw [← he_orth.map_eq, integral_map_equiv]
    have h_eq :
        (fun p : ℝ × (Fin d → ℝ) => scaleVar w (e.symm p) * prodChi2_3Pdf (e.symm p)) =
          fun p : ℝ × (Fin d → ℝ) =>
            ((w 0) ^ 2 * (p.1⁻¹ * chi2_3Pdf p.1)) * prodChi2_3Pdf p.2 +
              chi2_3Pdf p.1 * (scaleVar (Fin.tail w) p.2 * prodChi2_3Pdf p.2) := by
      ext p
      rw [piFinSuccAbove_zero_symm_apply, scaleVar_cons, prodChi2_3Pdf_cons, div_eq_mul_inv]
      ring
    have h1 :
        Integrable
          (fun p : ℝ × (Fin d → ℝ) => ((w 0) ^ 2 * (p.1⁻¹ * chi2_3Pdf p.1)) * prodChi2_3Pdf p.2)
          (μ_pos.prod ν_pos) :=
      (integrable_chi2_3Pdf_inv_Ioi.const_mul ((w 0) ^ 2)).mul_prod (integrable_prodChi2_3Pdf d)
    have h2 :
        Integrable
          (fun p : ℝ × (Fin d → ℝ) =>
            chi2_3Pdf p.1 * (scaleVar (Fin.tail w) p.2 * prodChi2_3Pdf p.2))
          (μ_pos.prod ν_pos) :=
      integrable_chi2_3Pdf_Ioi.mul_prod (prodChi2_3_scaleVar_integrable (Fin.tail w))
    rw [h_eq, integral_add h1 h2,
      integral_prod_mul (μ := μ_pos) (ν := ν_pos)
        (fun x : ℝ => (w 0) ^ 2 * (x⁻¹ * chi2_3Pdf x)) prodChi2_3Pdf,
      integral_prod_mul (μ := μ_pos) (ν := ν_pos)
        chi2_3Pdf (fun y : Fin d → ℝ => scaleVar (Fin.tail w) y * prodChi2_3Pdf y),
      integral_const_mul, chi2_3Pdf_inv_moment_eq_one, prodChi2_3_integral_eq_one d,
      chi2_3Pdf_integral_eq_one, ih (Fin.tail w), eucSq_succ]
    ring

end KomlosConjecture.Init.GaussianMixtureND

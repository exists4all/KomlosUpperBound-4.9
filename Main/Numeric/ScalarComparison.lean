import Main.Init.PsiFunction
import Main.Grid.CertificateGrid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Numeric.ScalarComparison

open KomlosConjecture.Init.PsiFunction KomlosConjecture.Grid.CertificateGrid

noncomputable def JFun (b : Fin M_grid → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin M_grid, b j * psi (xGrid j.succ) s

noncomputable def JDeriv (b : Fin M_grid → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin M_grid, b j * psiDeriv (xGrid j.succ) s

noncomputable def JDeriv2 (b : Fin M_grid → ℝ) (s : ℝ) : ℝ :=
  ∑ j : Fin M_grid, b j * psiDeriv2 (xGrid j.succ) s

noncomputable def DFun (b : Fin M_grid → ℝ) (s : ℝ) : ℝ :=
  JFun b 1 + (s - 1) * JDeriv b 1 - JFun b s

noncomputable def gTail (t : ℝ) : ℝ := (t - 1) * Real.exp (-t / 2)

noncomputable def JDerivBoxLower (b : Fin M_grid → ℝ) (lo hi : ℝ) : ℝ :=
  Real.sqrt lo * ∑ j : Fin M_grid,
    b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) * Real.exp (-hi * (rGrid j) ^ 2 / 2)

noncomputable def JDeriv2Region3Sum (b : Fin M_grid → ℝ) : ℝ :=
  ∑ j : Fin M_grid, b j * xGrid j.succ * gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2))

lemma JFun_nonneg {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j) (s : ℝ) : 0 ≤ JFun b s := by
  unfold JFun
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (hb j) (psi_nonneg (xGrid j.succ) s)

lemma JFun_mono {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) : JFun b s₁ ≤ JFun b s₂ := by
  unfold JFun
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (psi_mono_s (xGrid_succ_pos j).le hs₁ hle) (hb j)

lemma JFun_continuousOn (b : Fin M_grid → ℝ) : ContinuousOn (JFun b) (Set.Ici 0) := by
  have hsum : ∀ s : Finset (Fin M_grid),
      ContinuousOn (fun u => ∑ j ∈ s, b j * psi (xGrid j.succ) u) (Set.Ici 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have heq : (fun u : ℝ => ∑ j ∈ (∅ : Finset (Fin M_grid)), b j * psi (xGrid j.succ) u) =
          fun _ => 0 := by
        ext u
        simp
      rw [heq]
      exact continuousOn_const
    | @insert a s ha ih =>
      have heq : (fun u => ∑ j ∈ insert a s, b j * psi (xGrid j.succ) u) =
          fun u => b a * psi (xGrid a.succ) u + ∑ j ∈ s, b j * psi (xGrid j.succ) u := by
        ext u
        exact Finset.sum_insert ha
      rw [heq]
      exact (continuousOn_const.mul (psi_continuousOn (xGrid_succ_pos a))).add ih
  change ContinuousOn (fun u => ∑ j ∈ (Finset.univ : Finset (Fin M_grid)),
    b j * psi (xGrid j.succ) u) (Set.Ici 0)
  exact hsum Finset.univ

lemma JFun_hasDerivAt (b : Fin M_grid → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (JFun b) (JDeriv b s) s := by
  change HasDerivAt (fun u => ∑ j ∈ (Finset.univ : Finset (Fin M_grid)),
      b j * psi (xGrid j.succ) u)
    (∑ j ∈ (Finset.univ : Finset (Fin M_grid)), b j * psiDeriv (xGrid j.succ) s) s
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (psi_hasDerivAt (xGrid_succ_pos j) hs).const_mul (b j)

lemma JDeriv_hasDerivAt (b : Fin M_grid → ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (JDeriv b) (JDeriv2 b s) s := by
  change HasDerivAt (fun u => ∑ j ∈ (Finset.univ : Finset (Fin M_grid)),
      b j * psiDeriv (xGrid j.succ) u)
    (∑ j ∈ (Finset.univ : Finset (Fin M_grid)), b j * psiDeriv2 (xGrid j.succ) s) s
  refine HasDerivAt.fun_sum fun j _ => ?_
  exact (psiDeriv_hasDerivAt (xGrid_succ_pos j) hs).const_mul (b j)

lemma JDeriv_nonneg {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j) {s : ℝ} (hs : 0 < s) :
    0 ≤ JDeriv b s := by
  unfold JDeriv
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (hb j) (psiDeriv_nonneg (xGrid_succ_pos j).le hs)

lemma JFun_le_two_s_JDeriv {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j) {s : ℝ} (hs : 0 < s) :
    JFun b s ≤ 2 * s * JDeriv b s := by
  unfold JFun JDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm : psi (xGrid j.succ) s ≤ 2 * s * psiDeriv (xGrid j.succ) s :=
    psi_le_two_s_psiDeriv (xGrid_succ_pos j) hs
  calc b j * psi (xGrid j.succ) s
      ≤ b j * (2 * s * psiDeriv (xGrid j.succ) s) :=
        mul_le_mul_of_nonneg_left hterm (hb j)
    _ = (2 * s) * (b j * psiDeriv (xGrid j.succ) s) := by ring

lemma JDerivBoxLower_le_JDeriv {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    {lo hi z : ℝ} (hlo : 0 < lo) (hz1 : lo ≤ z) (hz2 : z ≤ hi) :
    JDerivBoxLower b lo hi ≤ JDeriv b (1 / z) := by
  have hz : 0 < z := lt_of_lt_of_le hlo hz1
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  unfold JDerivBoxLower JDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hx : 0 < xGrid j.succ := xGrid_succ_pos j
  have hfront :
      xGrid j.succ / Real.sqrt (2 * Real.pi * (1 / z)) =
        Real.sqrt z * (xGrid j.succ / Real.sqrt (2 * Real.pi)) := by
    rw [show 2 * Real.pi * (1 / z) = (2 * Real.pi) / z by ring, Real.sqrt_div h2pi_pos.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hexp_arg : -1 / (2 * (1 / z) * xGrid j.succ ^ 2) = -z * (rGrid j) ^ 2 / 2 := by
    rw [rGrid_eq j, div_pow, one_pow]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, inv_one]
    ring
  have hsqrt_le : Real.sqrt lo ≤ Real.sqrt z := Real.sqrt_le_sqrt hz1
  have hneg : -hi * (rGrid j) ^ 2 / 2 ≤ -z * (rGrid j) ^ 2 / 2 := by
    have hr : 0 ≤ (rGrid j) ^ 2 := sq_nonneg _
    linarith [mul_le_mul_of_nonneg_right hz2 hr]
  have hexp_le : Real.exp (-hi * (rGrid j) ^ 2 / 2) ≤ Real.exp (-z * (rGrid j) ^ 2 / 2) :=
    Real.exp_le_exp.mpr hneg
  have hcoeff_nn : 0 ≤ b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) :=
    mul_nonneg (hb j) (div_nonneg hx.le (Real.sqrt_nonneg _))
  have hinner :
      b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) * Real.exp (-hi * (rGrid j) ^ 2 / 2) ≤
        b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) * Real.exp (-z * (rGrid j) ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hexp_le hcoeff_nn
  calc Real.sqrt lo *
          (b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) * Real.exp (-hi * (rGrid j) ^ 2 / 2))
      ≤ Real.sqrt z *
          (b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) * Real.exp (-z * (rGrid j) ^ 2 / 2)) := by
        refine mul_le_mul hsqrt_le hinner ?_ (Real.sqrt_nonneg z)
        exact mul_nonneg hcoeff_nn (Real.exp_pos _).le
    _ = b j * psiDeriv (xGrid j.succ) (1 / z) := by
        unfold psiDeriv
        rw [hfront, hexp_arg]
        ring

private lemma gTail_hasDerivAt (u : ℝ) :
    HasDerivAt gTail ((3 - u) / 2 * Real.exp (-u / 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have harg : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) u := by
    have h := ((hasDerivAt_id u).neg).div_const (2 : ℝ)
    refine h.congr_deriv ?_
    ring
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / 2)) (Real.exp (-u / 2) * (-1 / 2)) u :=
    harg.exp
  have hprod : HasDerivAt gTail
      (1 * Real.exp (-u / 2) + (u - 1) * (Real.exp (-u / 2) * (-1 / 2))) u :=
    h1.fun_mul h2
  refine hprod.congr_deriv ?_
  ring

lemma gTail_le_min_three {t B : ℝ} (ht0 : 0 ≤ t) (htB : t ≤ B) :
    gTail t ≤ gTail (min 3 B) := by
  have hmono : MonotoneOn gTail (Set.Icc 0 3) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 3)
      (fun u _ => (gTail_hasDerivAt u).continuousAt.continuousWithinAt)
      (fun u _ => (gTail_hasDerivAt u).hasDerivWithinAt) ?_
    intro u hu
    have hu3 : u ≤ 3 := (Set.mem_Icc.mp (interior_subset hu)).2
    have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
    have hlin : 0 ≤ (3 - u) / 2 := by linarith
    exact mul_nonneg hlin hexp
  have hanti : AntitoneOn gTail (Set.Ici 3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 3)
      (fun u _ => (gTail_hasDerivAt u).continuousAt.continuousWithinAt)
      (fun u _ => (gTail_hasDerivAt u).hasDerivWithinAt) ?_
    intro u hu
    have hu3 : 3 ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have hexp : 0 ≤ Real.exp (-u / 2) := (Real.exp_pos _).le
    have hlin : (3 - u) / 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg hlin hexp
  by_cases hB : B ≤ 3
  · rw [min_eq_right hB]
    exact hmono (Set.mem_Icc.mpr ⟨ht0, le_trans htB hB⟩)
      (Set.mem_Icc.mpr ⟨le_trans ht0 htB, hB⟩) htB
  · have h3B : 3 ≤ B := le_of_not_ge hB
    rw [min_eq_left h3B]
    by_cases ht3 : t ≤ 3
    · exact hmono (Set.mem_Icc.mpr ⟨ht0, ht3⟩)
        (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) ht3
    · have h3t : 3 ≤ t := le_of_not_ge ht3
      exact hanti (Set.mem_Ici.mpr (le_refl 3)) (Set.mem_Ici.mpr h3t) h3t

lemma JDeriv2_le_region3 {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j) {s : ℝ} (hs : 4 / 5 ≤ s) :
    JDeriv2 b s ≤ (1 / (2 * Real.sqrt (2 * Real.pi) * s ^ ((3 : ℝ) / 2))) * JDeriv2Region3Sum b := by
  have hs_pos : 0 < s := by linarith
  have hpow : 0 < s ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hc_nn : 0 ≤ 1 / (2 * Real.sqrt (2 * Real.pi) * s ^ ((3 : ℝ) / 2)) := by positivity
  unfold JDeriv2 JDeriv2Region3Sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hx : 0 < xGrid j.succ := xGrid_succ_pos j
  let t : ℝ := (1 / s) * (rGrid j) ^ 2
  have ht0 : 0 ≤ t := by positivity
  have hinv_le : 1 / s ≤ (5 / 4 : ℝ) := by
    rw [div_le_iff₀ hs_pos]
    linarith
  have htB : t ≤ (5 / 4 : ℝ) * (rGrid j) ^ 2 :=
    mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
  have hgt : gTail t ≤ gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2)) :=
    gTail_le_min_three ht0 htB
  have harg1 : 1 / (s * xGrid j.succ ^ 2) = (1 / s) * (rGrid j) ^ 2 := by
    rw [rGrid_eq j, div_pow, one_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have harg2 : -1 / (2 * s * xGrid j.succ ^ 2) = -((1 / s) * (rGrid j) ^ 2) / 2 := by
    rw [rGrid_eq j, div_pow, one_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  calc b j * psiDeriv2 (xGrid j.succ) s
      = (1 / (2 * Real.sqrt (2 * Real.pi) * s ^ ((3 : ℝ) / 2))) *
          (b j * xGrid j.succ * gTail t) := by
        unfold psiDeriv2 gTail
        dsimp [t]
        rw [harg1, harg2]
        ring
    _ ≤ (1 / (2 * Real.sqrt (2 * Real.pi) * s ^ ((3 : ℝ) / 2))) *
          (b j * xGrid j.succ * gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc_nn
        exact mul_le_mul_of_nonneg_left hgt (mul_nonneg (hb j) hx.le)

lemma tangent_ineq_of_regions {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    (hR1 : 0 ≤ JFun b 1 - JDeriv b 1 - (1 / 25 : ℝ) * JDeriv b (1 / 50))
    (hR2 : ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50,
      ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ z ∧ z ≤ hi ∧ JDeriv b 1 ≤ JDerivBoxLower b lo hi)
    (hR3 : JDeriv2Region3Sum b ≤ 0) :
    ∀ s : ℝ, 0 ≤ s → JFun b s ≤ JFun b 1 + (s - 1) * JDeriv b 1 := by
  intro s hs0
  suffices hD : 0 ≤ DFun b s by
    unfold DFun at hD
    linarith
  let D' : ℝ → ℝ := fun u => JDeriv b 1 - JDeriv b u
  have hDFun_one : DFun b 1 = 0 := by
    unfold DFun
    ring
  have hD'_one : D' 1 = 0 := by
    dsimp [D']
    ring
  have hDFun_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt (DFun b) (D' u) u := by
    intro u hu
    have hconst : HasDerivAt (fun _ : ℝ => JFun b 1) 0 u := hasDerivAt_const u (JFun b 1)
    have hlin : HasDerivAt (fun x : ℝ => (x - 1) * JDeriv b 1) (1 * JDeriv b 1) u :=
      ((hasDerivAt_id u).sub_const 1).mul_const (JDeriv b 1)
    have h := (hconst.fun_add hlin).fun_sub (JFun_hasDerivAt b hu)
    change HasDerivAt (DFun b) (0 + 1 * JDeriv b 1 - JDeriv b u) u at h
    refine h.congr_deriv ?_
    dsimp [D']
    ring
  have hD'_deriv : ∀ {u : ℝ}, 0 < u → HasDerivAt D' (-JDeriv2 b u) u := by
    intro u hu
    exact (JDeriv_hasDerivAt b hu).const_sub (JDeriv b 1)
  have hReg1 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 50 → 0 ≤ DFun b u := by
    intro u hu0 hu_le
    have hJ1 : JFun b u ≤ JFun b (1 / 50) := JFun_mono hb hu0 hu_le
    have hJ2 : JFun b (1 / 50) ≤ 2 * (1 / 50 : ℝ) * JDeriv b (1 / 50) :=
      JFun_le_two_s_JDeriv hb (by norm_num)
    have hJd1 : 0 ≤ JDeriv b 1 := JDeriv_nonneg hb one_pos
    have huJd1 : 0 ≤ u * JDeriv b 1 := mul_nonneg hu0 hJd1
    have hlin : (u - 1) * JDeriv b 1 = u * JDeriv b 1 - JDeriv b 1 := by ring
    unfold DFun
    rw [hlin]
    linarith
  have hD'_mono : MonotoneOn D' (Set.Ici (4 / 5 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (4 / 5 : ℝ))
      (fun u hu => (hD'_deriv (by
        have hu' : (4 / 5 : ℝ) ≤ u := Set.mem_Ici.mp hu
        linarith)).continuousAt.continuousWithinAt)
      (fun u hu => (hD'_deriv (by
        have hu' : (4 / 5 : ℝ) ≤ u := Set.mem_Ici.mp (interior_subset hu)
        linarith)).hasDerivWithinAt) ?_
    intro u hu
    have hu45 : (4 / 5 : ℝ) ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have hu_pos : 0 < u := by linarith
    have hpow : 0 < u ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hu_pos _
    have hc_nn : 0 ≤ 1 / (2 * Real.sqrt (2 * Real.pi) * u ^ ((3 : ℝ) / 2)) := by positivity
    have hJ2_le : JDeriv2 b u ≤
        (1 / (2 * Real.sqrt (2 * Real.pi) * u ^ ((3 : ℝ) / 2))) * JDeriv2Region3Sum b :=
      JDeriv2_le_region3 hb hu45
    have hprod_le :
        (1 / (2 * Real.sqrt (2 * Real.pi) * u ^ ((3 : ℝ) / 2))) * JDeriv2Region3Sum b ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc_nn hR3
    linarith
  have hDFun_anti_3a : AntitoneOn (DFun b) (Set.Icc (4 / 5 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (4 / 5 : ℝ) 1)
      (fun u hu => (hDFun_deriv (by
        linarith [(Set.mem_Icc.mp hu).1])).continuousAt.continuousWithinAt)
      (fun u hu => (hDFun_deriv (by
        linarith [(Set.mem_Icc.mp (interior_subset hu)).1])).hasDerivWithinAt) ?_
    intro u hu
    have hu' := Set.mem_Icc.mp (interior_subset hu)
    have h1_mem : (1 : ℝ) ∈ Set.Ici (4 / 5 : ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hu_mem : u ∈ Set.Ici (4 / 5 : ℝ) := Set.mem_Ici.mpr hu'.1
    have hle := hD'_mono hu_mem h1_mem hu'.2
    rwa [hD'_one] at hle
  have hDFun_mono_3b : MonotoneOn (DFun b) (Set.Ici (1 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
      (fun u hu => (hDFun_deriv (by
        linarith [Set.mem_Ici.mp hu])).continuousAt.continuousWithinAt)
      (fun u hu => (hDFun_deriv (by
        linarith [Set.mem_Ici.mp (interior_subset hu)])).hasDerivWithinAt) ?_
    intro u hu
    have hu1 : (1 : ℝ) ≤ u := Set.mem_Ici.mp (interior_subset hu)
    have h1_mem : (1 : ℝ) ∈ Set.Ici (4 / 5 : ℝ) := Set.mem_Ici.mpr (by norm_num)
    have hu_mem : u ∈ Set.Ici (4 / 5 : ℝ) := Set.mem_Ici.mpr (by linarith)
    have hle := hD'_mono h1_mem hu_mem hu1
    rwa [hD'_one] at hle
  have hDFun_45 : 0 ≤ DFun b (4 / 5 : ℝ) := by
    have h45_mem : (4 / 5 : ℝ) ∈ Set.Icc (4 / 5 : ℝ) 1 :=
      Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (4 / 5 : ℝ) 1 :=
      Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
    have hle := hDFun_anti_3a h45_mem h1_mem (by norm_num)
    rwa [hDFun_one] at hle
  have hDFun_anti_2 : AntitoneOn (DFun b) (Set.Icc (1 / 50 : ℝ) (4 / 5 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (1 / 50 : ℝ) (4 / 5 : ℝ))
      (fun u hu => (hDFun_deriv (by
        linarith [(Set.mem_Icc.mp hu).1])).continuousAt.continuousWithinAt)
      (fun u hu => (hDFun_deriv (by
        linarith [(Set.mem_Icc.mp (interior_subset hu)).1])).hasDerivWithinAt) ?_
    intro u hu
    have hu' := Set.mem_Icc.mp (interior_subset hu)
    have hu_pos : 0 < u := by linarith [hu'.1]
    have hz_mem : (1 / u) ∈ Set.Icc (5 / 4 : ℝ) 50 := by
      refine Set.mem_Icc.mpr ⟨?_, ?_⟩
      · rw [le_div_iff₀ hu_pos]
        linarith [hu'.2]
      · rw [div_le_iff₀ hu_pos]
        linarith [hu'.1]
    obtain ⟨lo, hi, hlo, hloz, hzhi, hbox⟩ := hR2 (1 / u) hz_mem
    have hbox_le : JDerivBoxLower b lo hi ≤ JDeriv b (1 / (1 / u)) :=
      JDerivBoxLower_le_JDeriv hb hlo hloz hzhi
    simp only [one_div, inv_inv] at hbox_le
    dsimp [D']
    linarith
  by_cases hs1 : s ≤ 1 / 50
  · exact hReg1 s hs0 hs1
  · have hs1_ge : 1 / 50 ≤ s := le_of_not_ge hs1
    by_cases hs2 : s ≤ 4 / 5
    · have hs_mem : s ∈ Set.Icc (1 / 50 : ℝ) (4 / 5 : ℝ) := Set.mem_Icc.mpr ⟨hs1_ge, hs2⟩
      have h45_mem : (4 / 5 : ℝ) ∈ Set.Icc (1 / 50 : ℝ) (4 / 5 : ℝ) :=
        Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
      have hle : DFun b (4 / 5 : ℝ) ≤ DFun b s := hDFun_anti_2 hs_mem h45_mem hs2
      linarith [hDFun_45]
    · have hs2_ge : 4 / 5 ≤ s := le_of_not_ge hs2
      by_cases hs3 : s ≤ 1
      · have hs_mem : s ∈ Set.Icc (4 / 5 : ℝ) 1 := Set.mem_Icc.mpr ⟨hs2_ge, hs3⟩
        have h1_mem : (1 : ℝ) ∈ Set.Icc (4 / 5 : ℝ) 1 :=
          Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
        have hle : DFun b 1 ≤ DFun b s := hDFun_anti_3a hs_mem h1_mem hs3
        rwa [hDFun_one] at hle
      · have hs3_ge : 1 ≤ s := le_of_not_ge hs3
        have h1_mem : (1 : ℝ) ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr (le_refl 1)
        have hs_mem : s ∈ Set.Ici (1 : ℝ) := Set.mem_Ici.mpr hs3_ge
        have hle : DFun b 1 ≤ DFun b s := hDFun_mono_3b h1_mem hs_mem hs3_ge
        rwa [hDFun_one] at hle

end KomlosConjecture.Numeric.ScalarComparison

import Main.Foundation.InnerProduct
import Main.Grid.CertificateGrid
import Main.Init.PsiFunction
import Main.Grid.ProfileTable
import Main.Init.GaussianMixtureND
import Main.Numeric.ScalarComparison
import Main.Init.CosineND
import Main.Profile.WeightedErosion
import Main.Init.CosineVariation
import Main.Init.ErosionLowerBound
import Main.Propagation.Potentials
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Init.PotentialsInit

open MeasureTheory
open KomlosConjecture.Foundation.InnerProduct
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Init.PsiFunction
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Init.GaussianMixtureND
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Init.CosineND
open KomlosConjecture.Profile.WeightedErosion
open KomlosConjecture.Profile.MatchedDilation
open KomlosConjecture.Init.CosineVariation
open KomlosConjecture.Init.ErosionLowerBound
open KomlosConjecture.Propagation.Potentials

instance : NeZero N_grid := ⟨Nat.succ_ne_zero 159⟩

noncomputable def EFun (u : ℝ) : ℝ :=
  Real.exp (-u)

noncomputable def ZFun (P : ProfileData) (j : Fin (M_grid + 1)) (u : ℝ) : ℝ :=
  Real.exp (-u + P.HFun j u)

noncomputable def A0Val (P : ProfileData) : ℝ :=
  ∑ i : Fin N_grid, P.speedVal i * (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ))

noncomputable def B0Val (P : ProfileData) : ℝ :=
  ∑ i : Fin N_grid, P.LVal i * (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ))

noncomputable def betaVal (P : ProfileData) (j : Fin (M_grid + 1)) : ℝ :=
  ∑ i : Fin N_grid, P.speedVal i *
    ((ZFun P j (uGrid i.castSucc) - ZFun P j (uGrid i.succ)) / (1 - P.hExt i j) -
      (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ)))

noncomputable def gammaVal (P : ProfileData) (j : Fin (M_grid + 1)) : ℝ :=
  ∑ i : Fin N_grid, P.dVal i * (ZFun P j (uGrid i.succ) - EFun (uGrid i.succ))

noncomputable def bAVal (P : ProfileData) (j : Fin M_grid) : ℝ :=
  betaVal P j.castSucc - betaVal P j.succ

noncomputable def bBVal (P : ProfileData) (j : Fin M_grid) : ℝ :=
  gammaVal P j.castSucc - gammaVal P j.succ

noncomputable def AVal (P : ProfileData) : ℝ :=
  A0Val P - JFun (bAVal P) 1

noncomputable def BVal (P : ProfileData) : ℝ :=
  B0Val P + JFun (bBVal P) 1

private lemma EFun_continuous : Continuous EFun :=
  Real.continuous_exp.comp continuous_neg

private lemma ZFun_continuous (P : ProfileData) (j : Fin (M_grid + 1)) : Continuous (ZFun P j) :=
  Real.continuous_exp.comp (continuous_neg.add (HFun_continuous P j))

private lemma ZFun_succ_le_castSucc (P : ProfileData) (j : Fin M_grid) (u : ℝ) :
    ZFun P j.succ u ≤ ZFun P j.castSucc u := by
  unfold ZFun
  have h := HFun_antitone P u (Fin.castSucc_le_succ j)
  dsimp only at h
  exact Real.exp_le_exp.mpr (by linarith)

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

private lemma continuous_ZFun_diff_linComb (P : ProfileData) (c : Fin M_grid → ℝ) :
    Continuous (fun u : ℝ =>
      ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j) := by
  refine continuous_sum_univ fun j => ?_
  exact ((ZFun_continuous P j.castSucc).sub (ZFun_continuous P j.succ)).mul continuous_const

private lemma integrableOn_sum_univ {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (Fin d → ℝ)}
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ j, IntegrableOn (g j) S) :
    IntegrableOn (fun v => ∑ j : ι, g j v) S := by
  have h : ∀ s : Finset ι, IntegrableOn (fun v => ∑ j ∈ s, g j v) S := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) S)
    | @insert a s ha ih =>
        have heq : (fun v => ∑ j ∈ insert a s, g j v) = fun v => g a v + ∑ j ∈ s, g j v := by
          ext v
          exact Finset.sum_insert ha
        rw [heq]
        exact (hg a).add ih
  exact h Finset.univ

private lemma integral_set_sum_univ {d : ℕ} {ι : Type*} [Fintype ι] {S : Set (Fin d → ℝ)}
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ j, IntegrableOn (g j) S) :
    (∫ v in S, ∑ j : ι, g j v) = ∑ j : ι, ∫ v in S, g j v := by
  have h : ∀ s : Finset ι,
      (∫ v in S, ∑ j ∈ s, g j v) = ∑ j ∈ s, ∫ v in S, g j v := by
    intro s
    classical
    have h_int : ∀ s' : Finset ι, IntegrableOn (fun v => ∑ j ∈ s', g j v) S := by
      intro s'
      induction s' using Finset.induction_on with
      | empty =>
          simpa only [Finset.sum_empty] using
            (integrableOn_zero : IntegrableOn (fun _ => (0 : ℝ)) S)
      | @insert b t hb iht =>
          have heq : (fun v => ∑ j ∈ insert b t, g j v) = fun v => g b v + ∑ j ∈ t, g j v := by
            ext v
            exact Finset.sum_insert hb
          rw [heq]
          exact (hg b).add iht
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, integral_zero]
    | @insert a s ha ih =>
        have heq : (fun v => ∑ j ∈ insert a s, g j v) = fun v => g a v + ∑ j ∈ s, g j v := by
          ext v
          exact Finset.sum_insert ha
        rw [heq, integral_add (hg a) (h_int s), ih, Finset.sum_insert ha]
  exact h Finset.univ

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
  rw [← hsum_adj]
  have hsum_fin :
      ∑ i : Fin N_grid, ∫ u in (uGrid i.castSucc)..(uGrid i.succ), F i u =
        ∑ i : Fin N_grid, ∫ u in (a (i : ℕ))..(a ((i : ℕ) + 1)), G u := by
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
    exact (hGF i u ⟨hu.1.le, hu.2⟩).symm
  rw [hsum_fin, Fin.sum_univ_eq_sum_range (fun k => ∫ u in (a k)..(a (k + 1)), G u) N_grid]

private lemma integral_EFun_interval {a b : ℝ} (hab : a ≤ b) :
    ∫ u in a..b, EFun u = Real.exp (-a) - Real.exp (-b) := by
  have hderiv : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => -Real.exp (-t)) (EFun u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u := h1.exp
    refine h2.neg.congr_deriv ?_
    unfold EFun
    ring
  have hcont : ContinuousOn (fun t : ℝ => -Real.exp (-t)) (Set.Icc a b) :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
    (EFun_continuous.intervalIntegrable a b)
  linarith

private lemma integral_ZFun_interval (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) :
    ∫ u in (uGrid i.castSucc)..(uGrid i.succ), ZFun P j u =
      (ZFun P j (uGrid i.castSucc) - ZFun P j (uGrid i.succ)) / (1 - P.hExt i j) := by
  let a : ℝ := uGrid i.castSucc
  let b : ℝ := uGrid i.succ
  let α : ℝ := 1 - P.hExt i j
  have hab : a ≤ b := uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  have hα_pos : 0 < α := sub_pos.mpr (hExt_lt_one P i j)
  have hα_ne : α ≠ 0 := hα_pos.ne'
  let G : ℝ → ℝ := fun u => Real.exp (-a + P.HFun j a - α * (u - a))
  have hG_cont : Continuous G :=
    Real.continuous_exp.comp
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
  have hZG : ∀ u ∈ Set.Icc a b, ZFun P j u = G u := by
    intro u hu
    unfold ZFun
    dsimp only [G]
    rw [HFun_on_interval P i j hu]
    congr 1
    dsimp only [α]
    ring
  have hGa : G a = ZFun P j a := (hZG a ⟨le_rfl, hab⟩).symm
  have hGb : G b = ZFun P j b := (hZG b ⟨hab, le_rfl⟩).symm
  have hderiv : ∀ u ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ => -G t / α) (G u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => α * (t - a)) (α * 1) u :=
      ((hasDerivAt_id u).sub_const a).const_mul α
    have h2 : HasDerivAt (fun t : ℝ => -a + P.HFun j a - α * (t - a)) (-(α * 1)) u :=
      h1.const_sub (-a + P.HFun j a)
    have h3 : HasDerivAt G (G u * (-(α * 1))) u := h2.exp
    refine (h3.neg.div_const α).congr_deriv ?_
    rw [mul_one, mul_neg, neg_neg, mul_div_cancel_right₀ (G u) hα_ne]
  have hF_cont : ContinuousOn (fun t : ℝ => -G t / α) (Set.Icc a b) :=
    (hG_cont.neg.div_const α).continuousOn
  have hcongr : ∫ u in a..b, ZFun P j u = ∫ u in a..b, G u := by
    refine intervalIntegral.integral_congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hab] at hu
    exact hZG u ⟨hu.1.le, hu.2.le⟩
  change ∫ u in a..b, ZFun P j u = (ZFun P j a - ZFun P j b) / α
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hderiv
    (hG_cont.intervalIntegrable a b), hGa, hGb]
  ring

private lemma integrableOn_JFun_scaleVar_prodChi2_3 {d : ℕ} (b : Fin M_grid → ℝ) (w : Fin d → ℝ) :
    IntegrableOn (fun v : Fin d → ℝ => JFun b (scaleVar w v) * prodChi2_3Pdf v) (posOrthant d) := by
  have heq :
      (fun v : Fin d → ℝ => JFun b (scaleVar w v) * prodChi2_3Pdf v) =
        fun v => ∑ j : Fin M_grid,
          b j * (psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v) := by
    ext v
    unfold JFun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact integrableOn_sum_univ fun j =>
    (integrableOn_psi_scaleVar_prodChi2_3 j w).const_mul (b j)

private lemma integral_JFun_scaleVar_eq_sum {d : ℕ} (b : Fin M_grid → ℝ) (w : Fin d → ℝ) :
    ∫ v in posOrthant d, JFun b (scaleVar w v) * prodChi2_3Pdf v =
      ∑ j : Fin M_grid,
        b j * ∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v := by
  have heq :
      (fun v : Fin d → ℝ => JFun b (scaleVar w v) * prodChi2_3Pdf v) =
        fun v => ∑ j : Fin M_grid,
          b j * (psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v) := by
    ext v
    unfold JFun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [heq, integral_set_sum_univ fun j =>
    (integrableOn_psi_scaleVar_prodChi2_3 j w).const_mul (b j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul (b j) _

private lemma erosionMass_prodCosine_ge_chi2_sub {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ) :
    EFun u - ∑ j : Fin M_grid,
      (ZFun P j.castSucc u - ZFun P j.succ u) *
        (∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v) ≤
      erosionMass P w (prodCosine (d := d)) u := by
  have h := erosionMass_prodCosine_ge_chi2 P w u
  have heq :
      Real.exp (-u) * (1 - ∑ j : Fin M_grid,
        (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
          (∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v)) =
      EFun u - ∑ j : Fin M_grid,
        (ZFun P j.castSucc u - ZFun P j.succ u) *
          (∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v) := by
    rw [mul_sub, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold ZFun
    rw [Real.exp_add, Real.exp_add]
    ring
  linarith

lemma A0Val_eq_integral (P : ProfileData) :
    A0Val P = ∫ u in (0 : ℝ)..8, speedFun P u * EFun u := by
  rw [integral_zero_eight_piecewise_grid
    (fun u => speedFun P u * EFun u)
    (fun i u => P.speedVal i * EFun u)
    (fun i => continuous_const.mul EFun_continuous)
    (fun i u hu => by simp only [speedFun, timeIntervalIdx_eq_of_mem_Ico hu])]
  unfold A0Val
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  rw [intervalIntegral.integral_const_mul, integral_EFun_interval hle]

lemma B0Val_eq_sub (P : ProfileData) :
    B0Val P = P.LVal 0 - ∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ) := by
  let L_ext : Fin (N_grid + 1) → ℝ := Fin.snoc P.LVal 0
  have htel :
      ∑ i : Fin N_grid,
        (L_ext i.castSucc * EFun (uGrid i.castSucc) - L_ext i.succ * EFun (uGrid i.succ)) =
      L_ext 0 * EFun (uGrid 0) - L_ext (Fin.last N_grid) * EFun (uGrid (Fin.last N_grid)) := by
    have h1 := Fin.sum_univ_castSucc (fun k : Fin (N_grid + 1) => L_ext k * EFun (uGrid k))
    have h2 := Fin.sum_univ_succ (fun k : Fin (N_grid + 1) => L_ext k * EFun (uGrid k))
    rw [Finset.sum_sub_distrib]
    linarith
  have h0_idx : (0 : Fin (N_grid + 1)) = (0 : Fin N_grid).castSucc := Fin.ext (by simp)
  have hL0 : L_ext 0 = P.LVal 0 := by
    dsimp only [L_ext]
    rw [h0_idx, Fin.snoc_castSucc]
  have hLlast : L_ext (Fin.last N_grid) = 0 := by
    dsimp only [L_ext]
    rw [Fin.snoc_last]
  have hE0 : EFun (uGrid 0) = 1 := by
    rw [uGrid_zero]
    simp [EFun]
  rw [hL0, hLlast, hE0, mul_one, zero_mul, sub_zero] at htel
  have hsplit :
      B0Val P =
        (∑ i : Fin N_grid,
          (L_ext i.castSucc * EFun (uGrid i.castSucc) - L_ext i.succ * EFun (uGrid i.succ))) -
        ∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ) := by
    rw [← Finset.sum_sub_distrib]
    unfold B0Val
    refine Finset.sum_congr rfl fun i _ => ?_
    have hLi : L_ext i.castSucc = P.LVal i := by
      dsimp only [L_ext]
      rw [Fin.snoc_castSucc]
    have hdi : P.dVal i = L_ext i.castSucc - L_ext i.succ := rfl
    rw [hdi, hLi]
    dsimp only [EFun]
    ring
  rw [hsplit, htel]

lemma betaVal_eq_integral (P : ProfileData) (j : Fin (M_grid + 1)) :
    betaVal P j = ∫ u in (0 : ℝ)..8, speedFun P u * (ZFun P j u - EFun u) := by
  rw [integral_zero_eight_piecewise_grid
    (fun u => speedFun P u * (ZFun P j u - EFun u))
    (fun i u => P.speedVal i * (ZFun P j u - EFun u))
    (fun i => continuous_const.mul ((ZFun_continuous P j).sub EFun_continuous))
    (fun i u hu => by simp only [speedFun, timeIntervalIdx_eq_of_mem_Ico hu])]
  unfold betaVal
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((ZFun_continuous P j).intervalIntegrable _ _)
      (EFun_continuous.intervalIntegrable _ _),
    integral_ZFun_interval P i j, integral_EFun_interval hle]

private lemma bAVal_eq_sum_integral (P : ProfileData) (j : Fin M_grid) :
    bAVal P j = ∑ i : Fin N_grid,
      P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
        (ZFun P j.castSucc u - ZFun P j.succ u) := by
  unfold bAVal betaVal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_sub
    ((ZFun_continuous P j.castSucc).intervalIntegrable _ _)
    ((ZFun_continuous P j.succ).intervalIntegrable _ _),
    integral_ZFun_interval P i j.castSucc,
    integral_ZFun_interval P i j.succ]
  ring

lemma bAVal_eq_integral (P : ProfileData) (j : Fin M_grid) :
    bAVal P j = ∫ u in (0 : ℝ)..8, speedFun P u * (ZFun P j.castSucc u - ZFun P j.succ u) := by
  rw [integral_zero_eight_piecewise_grid
    (fun u => speedFun P u * (ZFun P j.castSucc u - ZFun P j.succ u))
    (fun i u => P.speedVal i * (ZFun P j.castSucc u - ZFun P j.succ u))
    (fun i => continuous_const.mul
      ((ZFun_continuous P j.castSucc).sub (ZFun_continuous P j.succ)))
    (fun i u hu => by simp only [speedFun, timeIntervalIdx_eq_of_mem_Ico hu])]
  rw [bAVal_eq_sum_integral P j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]

lemma bBVal_eq_sum (P : ProfileData) (j : Fin M_grid) :
    bBVal P j = ∑ i : Fin N_grid,
      P.dVal i * (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) := by
  unfold bBVal gammaVal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bAVal_nonneg (P : ProfileData) (j : Fin M_grid) : 0 ≤ bAVal P j := by
  rw [bAVal_eq_sum_integral P j]
  refine Finset.sum_nonneg fun i _ => ?_
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  refine mul_nonneg (speedVal_nonneg P i) ?_
  exact intervalIntegral.integral_nonneg hle fun u _ =>
    sub_nonneg.mpr (ZFun_succ_le_castSucc P j u)

lemma bBVal_nonneg (P : ProfileData) (j : Fin M_grid) : 0 ≤ bBVal P j := by
  rw [bBVal_eq_sum P j]
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (dVal_nonneg P i) (sub_nonneg.mpr (ZFun_succ_le_castSucc P j (uGrid i.succ)))

private lemma integral_ZFun_diff_linComb (P : ProfileData) (c : Fin M_grid → ℝ)
    (i : Fin N_grid) :
    ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
      (EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j) =
    (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ)) -
      ∑ j : Fin M_grid,
        (∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          (ZFun P j.castSucc u - ZFun P j.succ u)) * c j := by
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  have hint_sum :
      IntervalIntegrable
        (fun u : ℝ => ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j)
        volume (uGrid i.castSucc) (uGrid i.succ) :=
    (continuous_ZFun_diff_linComb P c).intervalIntegrable _ _
  have hint_term : ∀ j ∈ (Finset.univ : Finset (Fin M_grid)),
      IntervalIntegrable (fun u : ℝ => (ZFun P j.castSucc u - ZFun P j.succ u) * c j)
        volume (uGrid i.castSucc) (uGrid i.succ) := by
    intro j _
    have hcont : Continuous (fun u : ℝ => (ZFun P j.castSucc u - ZFun P j.succ u) * c j) :=
      ((ZFun_continuous P j.castSucc).sub (ZFun_continuous P j.succ)).mul continuous_const
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (EFun_continuous.intervalIntegrable _ _) hint_sum,
    integral_EFun_interval hle,
    intervalIntegral.integral_finsetSum hint_term]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq_mul :
      (fun u : ℝ => (ZFun P j.castSucc u - ZFun P j.succ u) * c j) =
        fun u => c j * (ZFun P j.castSucc u - ZFun P j.succ u) := by
    ext u
    ring
  rw [heq_mul, intervalIntegral.integral_const_mul, mul_comm]

private lemma potentialF_lower_eval (P : ProfileData) (c : Fin M_grid → ℝ) :
    ∑ i : Fin N_grid, P.speedVal i *
      ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
        (EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j) =
    A0Val P - ∑ j : Fin M_grid, bAVal P j * c j := by
  calc
    ∑ i : Fin N_grid, P.speedVal i *
        ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          (EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j)
      = ∑ i : Fin N_grid,
          (P.speedVal i * (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ)) -
            ∑ j : Fin M_grid,
              (P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
                (ZFun P j.castSucc u - ZFun P j.succ u)) * c j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_ZFun_diff_linComb P c i, mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ i : Fin N_grid,
          P.speedVal i * (Real.exp (-uGrid i.castSucc) - Real.exp (-uGrid i.succ))) -
          ∑ i : Fin N_grid, ∑ j : Fin M_grid,
            (P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
              (ZFun P j.castSucc u - ZFun P j.succ u)) * c j := by
          rw [Finset.sum_sub_distrib]
    _ = A0Val P - ∑ j : Fin M_grid,
          (∑ i : Fin N_grid, P.speedVal i * ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
            (ZFun P j.castSucc u - ZFun P j.succ u)) * c j := by
          unfold A0Val
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
    _ = A0Val P - ∑ j : Fin M_grid, bAVal P j * c j := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [bAVal_eq_sum_integral P j]

private lemma potentialF_prodCosine_ge_sub {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    (c : Fin M_grid → ℝ)
    (hc : ∀ u : ℝ,
      EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j ≤
        erosionMass P w (prodCosine (d := d)) u) :
    A0Val P - ∑ j : Fin M_grid, bAVal P j * c j ≤
      potentialF P w (prodCosine (d := d)) := by
  have hLB_cont :
      Continuous (fun u : ℝ =>
        EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j) :=
    EFun_continuous.sub (continuous_ZFun_diff_linComb P c)
  have hstep :
      ∑ i : Fin N_grid, P.speedVal i *
        ∫ u in (uGrid i.castSucc)..(uGrid i.succ),
          (EFun u - ∑ j : Fin M_grid, (ZFun P j.castSucc u - ZFun P j.succ u) * c j) ≤
        potentialF P w (prodCosine (d := d)) := by
    rw [potentialF_eq_sum P w prodCosine_admissible]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (speedVal_nonneg P i)
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    exact intervalIntegral.integral_mono_on hle
      (hLB_cont.intervalIntegrable _ _)
      ((erosionMass_continuous P w prodCosine_admissible).intervalIntegrable _ _)
      (fun u _ => hc u)
  rw [← potentialF_lower_eval P c]
  exact hstep

lemma potentialF_prodCosine_ge_chi2 {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) :
    A0Val P - ∫ v in posOrthant d, JFun (bAVal P) (scaleVar w v) * prodChi2_3Pdf v ≤
      potentialF P w (prodCosine (d := d)) := by
  have h := potentialF_prodCosine_ge_sub P w
    (fun j => ∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v)
    (erosionMass_prodCosine_ge_chi2_sub P w)
  rwa [← integral_JFun_scaleVar_eq_sum (bAVal P) w] at h

lemma potentialG_prodCosine_le_chi2 {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) :
    potentialG P w (prodCosine (d := d)) ≤
      B0Val P + ∫ v in posOrthant d, JFun (bBVal P) (scaleVar w v) * prodChi2_3Pdf v := by
  let ψInt : Fin M_grid → ℝ :=
    fun j => ∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v
  have hsum_lb :
      ∑ i : Fin N_grid, P.dVal i *
          (EFun (uGrid i.succ) -
            ∑ j : Fin M_grid,
              (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) * ψInt j) ≤
        ∑ i : Fin N_grid, P.dVal i * erosionMass P w (prodCosine (d := d)) (uGrid i.succ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left
      (erosionMass_prodCosine_ge_chi2_sub P w (uGrid i.succ)) (dVal_nonneg P i)
  have hsum_eval :
      ∑ i : Fin N_grid, P.dVal i *
          (EFun (uGrid i.succ) -
            ∑ j : Fin M_grid,
              (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) * ψInt j) =
        (∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ)) -
          ∫ v in posOrthant d, JFun (bBVal P) (scaleVar w v) * prodChi2_3Pdf v := by
    calc
      ∑ i : Fin N_grid, P.dVal i *
            (EFun (uGrid i.succ) -
              ∑ j : Fin M_grid,
                (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) * ψInt j)
        = ∑ i : Fin N_grid,
            (P.dVal i * EFun (uGrid i.succ) -
              ∑ j : Fin M_grid,
                P.dVal i * (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) *
                  ψInt j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_sub, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ)) -
            ∑ i : Fin N_grid, ∑ j : Fin M_grid,
              P.dVal i * (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ)) *
                ψInt j := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ)) -
            ∑ j : Fin M_grid,
              (∑ i : Fin N_grid,
                P.dVal i * (ZFun P j.castSucc (uGrid i.succ) - ZFun P j.succ (uGrid i.succ))) *
                ψInt j := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
      _ = (∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ)) -
            ∑ j : Fin M_grid, bBVal P j * ψInt j := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [bBVal_eq_sum P j]
      _ = (∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ)) -
            ∫ v in posOrthant d, JFun (bBVal P) (scaleVar w v) * prodChi2_3Pdf v := by
            rw [integral_JFun_scaleVar_eq_sum (bBVal P) w]
  have h0_eq : (⟨0, by decide⟩ : Fin N_grid) = 0 := Fin.ext (by simp)
  have hG_eq :
      potentialG P w (prodCosine (d := d)) =
        P.LVal 0 -
          ∑ i : Fin N_grid, P.dVal i * erosionMass P w (prodCosine (d := d)) (uGrid i.succ) := by
    unfold potentialG
    rw [prodCosine_mass_eq_one d, mul_one, h0_eq]
  have hB0 : B0Val P = P.LVal 0 - ∑ i : Fin N_grid, P.dVal i * EFun (uGrid i.succ) :=
    B0Val_eq_sub P
  rw [hG_eq, hB0]
  rw [hsum_eval] at hsum_lb
  linarith

lemma integral_JFun_scaleVar_le {d : ℕ} {b : Fin M_grid → ℝ} (hb : ∀ j, 0 ≤ b j)
    (htang : ∀ s : ℝ, 0 ≤ s → JFun b s ≤ JFun b 1 + (s - 1) * JDeriv b 1)
    {w : Fin d → ℝ} (hw : eucSq w ≤ 1) :
    ∫ v in posOrthant d, JFun b (scaleVar w v) * prodChi2_3Pdf v ≤ JFun b 1 := by
  have h_chi : Integrable (prodChi2_3Pdf (d := d)) (volume.restrict (posOrthant d)) :=
    Integrable.of_integral_ne_zero (by rw [prodChi2_3_integral_eq_one d]; exact one_ne_zero)
  have h_scale : Integrable (fun v : Fin d → ℝ => scaleVar w v * prodChi2_3Pdf v)
      (volume.restrict (posOrthant d)) :=
    prodChi2_3_scaleVar_integrable w
  have h_lhs_int : Integrable (fun v : Fin d → ℝ => JFun b (scaleVar w v) * prodChi2_3Pdf v)
      (volume.restrict (posOrthant d)) :=
    integrableOn_JFun_scaleVar_prodChi2_3 b w
  have h_rhs_int : Integrable
      (fun v : Fin d → ℝ =>
        (JFun b 1 - JDeriv b 1) * prodChi2_3Pdf v +
          JDeriv b 1 * (scaleVar w v * prodChi2_3Pdf v))
      (volume.restrict (posOrthant d)) :=
    (h_chi.const_mul (JFun b 1 - JDeriv b 1)).add (h_scale.const_mul (JDeriv b 1))
  have h_ae : ∀ᵐ v ∂((volume : Measure (Fin d → ℝ)).restrict (posOrthant d)),
      JFun b (scaleVar w v) * prodChi2_3Pdf v ≤
        (JFun b 1 - JDeriv b 1) * prodChi2_3Pdf v +
          JDeriv b 1 * (scaleVar w v * prodChi2_3Pdf v) :=
    ae_restrict_of_forall_mem (measurableSet_posOrthant d) fun v hv => by
      have hsv : 0 ≤ scaleVar w v := by
        unfold scaleVar
        exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hv i).le
      have ht := htang (scaleVar w v) hsv
      calc JFun b (scaleVar w v) * prodChi2_3Pdf v
          ≤ (JFun b 1 + (scaleVar w v - 1) * JDeriv b 1) * prodChi2_3Pdf v :=
            mul_le_mul_of_nonneg_right ht (prodChi2_3Pdf_nonneg v)
        _ = (JFun b 1 - JDeriv b 1) * prodChi2_3Pdf v +
              JDeriv b 1 * (scaleVar w v * prodChi2_3Pdf v) := by ring
  have h_le :
      ∫ v in posOrthant d, JFun b (scaleVar w v) * prodChi2_3Pdf v ≤
        ∫ v in posOrthant d,
          ((JFun b 1 - JDeriv b 1) * prodChi2_3Pdf v +
            JDeriv b 1 * (scaleVar w v * prodChi2_3Pdf v)) :=
    integral_mono_ae h_lhs_int h_rhs_int h_ae
  have h_rhs_eq :
      (∫ v in posOrthant d,
        ((JFun b 1 - JDeriv b 1) * prodChi2_3Pdf v +
          JDeriv b 1 * (scaleVar w v * prodChi2_3Pdf v))) =
        (JFun b 1 - JDeriv b 1) + JDeriv b 1 * eucSq w := by
    rw [integral_add (h_chi.const_mul _) (h_scale.const_mul _),
      integral_const_mul, integral_const_mul,
      prodChi2_3_integral_eq_one d, prodChi2_3_scaleVar_integral w, mul_one]
  rw [h_rhs_eq] at h_le
  have h_prod : (eucSq w - 1) * JDeriv b 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw) (JDeriv_nonneg hb one_pos)
  linarith

theorem potentialF_prodCosine_ge_AVal {d : ℕ} (P : ProfileData)
    (htangA : ∀ s : ℝ, 0 ≤ s → JFun (bAVal P) s ≤ JFun (bAVal P) 1 + (s - 1) * JDeriv (bAVal P) 1)
    {w : Fin d → ℝ} (hw : eucSq w ≤ 1) :
    AVal P ≤ potentialF P w (prodCosine (d := d)) := by
  have h1 := potentialF_prodCosine_ge_chi2 P w
  have h2 := integral_JFun_scaleVar_le (bAVal_nonneg P) htangA hw
  unfold AVal
  linarith

theorem potentialG_prodCosine_le_BVal {d : ℕ} (P : ProfileData)
    (htangB : ∀ s : ℝ, 0 ≤ s → JFun (bBVal P) s ≤ JFun (bBVal P) 1 + (s - 1) * JDeriv (bBVal P) 1)
    {w : Fin d → ℝ} (hw : eucSq w ≤ 1) :
    potentialG P w (prodCosine (d := d)) ≤ BVal P := by
  have h1 := potentialG_prodCosine_le_chi2 P w
  have h2 := integral_JFun_scaleVar_le (bBVal_nonneg P) htangB hw
  unfold BVal
  linarith

end KomlosConjecture.Init.PotentialsInit

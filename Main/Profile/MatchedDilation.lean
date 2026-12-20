import Main.Analysis.LogConcave
import Main.Grid.CertificateGrid
import Main.Analysis.Admissible
import Main.Analysis.Unimodal
import Main.Grid.ProfileTable
import Main.Analysis.Operators
import Main.Profile.Kernel
import Main.Analysis.Variation
import Main.Profile.WeightedErosion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Profile.MatchedDilation

open MeasureTheory
open scoped Pointwise
open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Analysis.Unimodal
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Analysis.Operators
open KomlosConjecture.Profile.Kernel
open KomlosConjecture.Analysis.Variation
open KomlosConjecture.Profile.WeightedErosion

noncomputable def matchedDilateOn {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) : ℝ :=
  sSup ((fun s : ℝ => kernelFun P i s * weightedErode P w u f (y + s • w)) ''
    Set.Icc (-P.LVal i) (P.LVal i))

noncomputable def timeIntervalIdx (u : ℝ) : Fin N_grid :=
  if h : ∃ i : Fin N_grid, u < uGrid i.succ then
    Fin.find (fun i : Fin N_grid => u < uGrid i.succ) h
  else ⟨N_grid - 1, by decide⟩

noncomputable def matchedDilate {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  matchedDilateOn P (timeIntervalIdx u) w u f

lemma timeIntervalIdx_eq_of_mem_Ico {i : Fin N_grid} {u : ℝ}
    (hu : u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ)) : timeIntervalIdx u = i := by
  have h : ∃ k : Fin N_grid, u < uGrid k.succ := ⟨i, hu.2⟩
  unfold timeIntervalIdx
  rw [dite_eq_left h, Fin.find_eq_iff]
  refine ⟨hu.2, fun j hj => ?_⟩
  have hj_le : j.succ ≤ i.castSucc := by
    rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    exact Nat.succ_le_of_lt (Fin.lt_def.mp hj)
  exact not_lt.mpr (le_trans (uGrid_strictMono.monotone hj_le) hu.1)

lemma matchedDilate_eq_on_Ico {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ico (uGrid i.castSucc) (uGrid i.succ)) (f : (Fin d → ℝ) → ℝ) :
    matchedDilate P w u f = matchedDilateOn P i w u f := by
  unfold matchedDilate
  rw [timeIntervalIdx_eq_of_mem_Ico hu]

private lemma continuous_weightedErode {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) : Continuous (weightedErode P w u f) := by
  have hfold : ∀ l : List (Fin M_grid), Continuous (l.foldr (erodeStep P w u) f) := by
    intro l
    induction l with
    | nil => exact hf
    | cons j l' ih => exact continuous_erode (aFun_nonneg P j u) w ih
  exact continuous_const.mul (hfold (List.finRange M_grid))

private lemma nonneg_weightedErode {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    0 ≤ weightedErode P w u f y := by
  have hfold : ∀ l : List (Fin M_grid), ∀ z, 0 ≤ l.foldr (erodeStep P w u) f z := by
    intro l
    induction l with
    | nil => exact hf
    | cons j l' ih => exact fun z => erode_nonneg ih z
  exact mul_nonneg (Real.exp_nonneg (-u)) (hfold (List.finRange M_grid) y)

private lemma matchedDilateOn_exists_mem_cont {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc (-P.LVal i) (P.LVal i),
      matchedDilateOn P i w u f y = kernelFun P i s * weightedErode P w u f (y + s • w) := by
  let ψ : ℝ → ℝ := fun s => kernelFun P i s * weightedErode P w u f (y + s • w)
  have hψ : Continuous ψ :=
    (kernelFun_continuous P i).mul
      ((continuous_weightedErode P w u hf).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hne : (Set.Icc (-P.LVal i) (P.LVal i)).Nonempty :=
    Set.nonempty_Icc.mpr (by linarith [LVal_nonneg P i])
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hψ.continuousOn
  have hmax' : ∀ s ∈ Set.Icc (-P.LVal i) (P.LVal i), ψ s ≤ ψ s₀ :=
    Filter.eventually_principal.mp hmax
  refine ⟨s₀, hs₀, le_antisymm ?_ ?_⟩
  · exact csSup_le (hne.image ψ) (by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs)
  · exact le_csSup ⟨ψ s₀, by rintro _ ⟨s, hs, rfl⟩; exact hmax' s hs⟩ ⟨s₀, hs₀, rfl⟩

lemma matchedDilateOn_exists_mem {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (y : Fin d → ℝ) :
    ∃ s ∈ Set.Icc (-P.LVal i) (P.LVal i),
      matchedDilateOn P i w u f y = kernelFun P i s * weightedErode P w u f (y + s • w) :=
  matchedDilateOn_exists_mem_cont P i w u hf.continuous y

lemma matchedDilateOn_eq_zero_of_compl {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) (u : ℝ) {K : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hsupp : ∀ y ∉ K, f y = 0) :
    ∀ y ∉ (K + (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)),
      matchedDilateOn P i w u f y = 0 := by
  intro y hy
  have hy0 : y ∉ K := by
    intro hyK
    apply hy
    exact Set.mem_add.mpr
      ⟨y, hyK, (-0) • w, ⟨0, ⟨by linarith [LVal_nonneg P i], LVal_nonneg P i⟩, rfl⟩, by simp⟩
  have himg : (fun s : ℝ => kernelFun P i s * weightedErode P w u f (y + s • w)) ''
      Set.Icc (-P.LVal i) (P.LVal i) = {0} := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hnot : y + s • w ∉ K := by
        intro hmem
        apply hy
        refine Set.mem_add.mpr ⟨y + s • w, hmem, (-s) • w, ⟨s, hs, rfl⟩, ?_⟩
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [weightedErode_eq_zero_of_compl P w u hf_nn hsupp _ hnot, mul_zero]
    · rintro rfl
      refine ⟨0, ⟨by linarith [LVal_nonneg P i], LVal_nonneg P i⟩, ?_⟩
      simp [weightedErode_eq_zero_of_compl P w u hf_nn hsupp y hy0]
  unfold matchedDilateOn
  rw [himg, csSup_singleton]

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

lemma admissible_matchedDilateOn {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Admissible (matchedDilateOn P i w u f) where
  continuous := by
    refine continuous_sSup_image_compact isCompact_Icc
      (Set.nonempty_Icc.mpr (by linarith [LVal_nonneg P i])) ?_
    exact ((kernelFun_continuous P i).comp continuous_snd).mul
      ((admissible_weightedErode P w u hf).continuous.comp
        (continuous_fst.add (continuous_snd.smul continuous_const)))
  hasCompactSupport := by
    have hK := isCompact_matchedDilate_support P i w hf.hasCompactSupport.isCompact
    refine HasCompactSupport.intro hK ?_
    refine matchedDilateOn_eq_zero_of_compl P i w u (admissible_nonneg hf) fun z hz => ?_
    exact Function.notMem_support.mp fun hs => hz (subset_tsupport f hs)
  logConcave := by
    refine ⟨fun y => Real.sSup_nonneg ?_, fun x y t ht0 ht1 => ?_⟩
    · rintro _ ⟨s, _, rfl⟩
      exact mul_nonneg (kernelFun_pos P i s).le
        (nonneg_weightedErode P w u (admissible_nonneg hf) _)
    · obtain ⟨sx, hsx, hdx⟩ := matchedDilateOn_exists_mem P i w u hf x
      obtain ⟨sy, hsy, hdy⟩ := matchedDilateOn_exists_mem P i w u hf y
      let st : ℝ := (1 - t) * sx + t * sy
      have h1t : 0 ≤ 1 - t := by linarith
      have hst : st ∈ Set.Icc (-P.LVal i) (P.LVal i) := by
        constructor
        · calc
            -P.LVal i = (1 - t) * (-P.LVal i) + t * (-P.LVal i) := by ring
            _ ≤ (1 - t) * sx + t * sy :=
                add_le_add (mul_le_mul_of_nonneg_left hsx.1 h1t)
                  (mul_le_mul_of_nonneg_left hsy.1 ht0.le)
        · calc
            (1 - t) * sx + t * sy
              ≤ (1 - t) * P.LVal i + t * P.LVal i :=
                add_le_add (mul_le_mul_of_nonneg_left hsx.2 h1t)
                  (mul_le_mul_of_nonneg_left hsy.2 ht0.le)
            _ = P.LVal i := by ring
      have harg : ((1 - t) • x + t • y) + st • w =
          (1 - t) • (x + sx • w) + t • (y + sy • w) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, st]
        ring
      have hκ_lc := (kernelFun_logConcave P i).2 sx sy t ht0 ht1
      simp only [smul_eq_mul] at hκ_lc
      let g := weightedErode P w u f
      have hg_adm := admissible_weightedErode P w u hf
      have hg_lc := hg_adm.logConcave.2 (x + sx • w) (y + sy • w) t ht0 ht1
      have hψ : Continuous (fun s : ℝ => kernelFun P i s * g (((1 - t) • x + t • y) + s • w)) :=
        (kernelFun_continuous P i).mul
          (hg_adm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hbdd : BddAbove ((fun s : ℝ => kernelFun P i s *
          g (((1 - t) • x + t • y) + s • w)) '' Set.Icc (-P.LVal i) (P.LVal i)) :=
        (isCompact_Icc.image hψ).bddAbove
      have hle_sup : kernelFun P i st * g (((1 - t) • x + t • y) + st • w) ≤
          matchedDilateOn P i w u f ((1 - t) • x + t • y) :=
        le_csSup hbdd ⟨st, hst, rfl⟩
      have hκx_nn : 0 ≤ kernelFun P i sx := (kernelFun_pos P i sx).le
      have hκy_nn : 0 ≤ kernelFun P i sy := (kernelFun_pos P i sy).le
      have hgx_nn : 0 ≤ g (x + sx • w) := admissible_nonneg hg_adm _
      have hgy_nn : 0 ≤ g (y + sy • w) := admissible_nonneg hg_adm _
      calc
        (matchedDilateOn P i w u f x) ^ (1 - t) * (matchedDilateOn P i w u f y) ^ t
          = (kernelFun P i sx * g (x + sx • w)) ^ (1 - t) *
              (kernelFun P i sy * g (y + sy • w)) ^ t := by rw [hdx, hdy]
        _ = ((kernelFun P i sx) ^ (1 - t) * (g (x + sx • w)) ^ (1 - t)) *
              ((kernelFun P i sy) ^ t * (g (y + sy • w)) ^ t) := by
            rw [Real.mul_rpow hκx_nn hgx_nn, Real.mul_rpow hκy_nn hgy_nn]
        _ = ((kernelFun P i sx) ^ (1 - t) * (kernelFun P i sy) ^ t) *
              ((g (x + sx • w)) ^ (1 - t) * (g (y + sy • w)) ^ t) := by ring
        _ ≤ kernelFun P i st * g ((1 - t) • (x + sx • w) + t • (y + sy • w)) := by
            apply mul_le_mul hκ_lc hg_lc
            · exact mul_nonneg (Real.rpow_nonneg hgx_nn _) (Real.rpow_nonneg hgy_nn _)
            · exact (kernelFun_pos P i st).le
        _ = kernelFun P i st * g (((1 - t) • x + t • y) + st • w) := by rw [harg]
        _ ≤ matchedDilateOn P i w u f ((1 - t) • x + t • y) := hle_sup

lemma evenFun_matchedDilateOn {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (heven : EvenFun f) :
    EvenFun (matchedDilateOn P i w u f) := by
  intro y
  have heven_g : EvenFun (weightedErode P w u f) := evenFun_weightedErode P w u hf heven
  unfold matchedDilateOn
  have heq :
      (fun s : ℝ => kernelFun P i s * weightedErode P w u f (-y + s • w)) ''
        Set.Icc (-P.LVal i) (P.LVal i) =
      (fun s : ℝ => kernelFun P i s * weightedErode P w u f (y + s • w)) ''
        Set.Icc (-P.LVal i) (P.LVal i) := by
    ext v
    simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : y + (-s) • w = -(-y + s • w) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      rw [kernelFun_even P i s, harg, heven_g (-y + s • w)]
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
      have harg : -y + (-s) • w = -(y + s • w) := by
        ext k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      rw [kernelFun_even P i s, harg, heven_g (y + s • w)]
  rw [heq]

lemma matchedDilateOn_mono {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {f g : (Fin d → ℝ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hg_cont : Continuous g)
    (hf_cont : Continuous f) (hfg : ∀ y, f y ≤ g y) (y : Fin d → ℝ) :
    matchedDilateOn P i w u f y ≤ matchedDilateOn P i w u g y := by
  obtain ⟨s, hs, hfx⟩ := matchedDilateOn_exists_mem_cont P i w u hf_cont y
  have hψ : Continuous (fun v : ℝ => kernelFun P i v * weightedErode P w u g (y + v • w)) :=
    (kernelFun_continuous P i).mul
      ((continuous_weightedErode P w u hg_cont).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun v : ℝ => kernelFun P i v * weightedErode P w u g (y + v • w)) ''
      Set.Icc (-P.LVal i) (P.LVal i)) :=
    (isCompact_Icc.image hψ).bddAbove
  have hmono : kernelFun P i s * weightedErode P w u f (y + s • w) ≤
      kernelFun P i s * weightedErode P w u g (y + s • w) :=
    mul_le_mul_of_nonneg_left (weightedErode_mono P w u hf_nn hfg (y + s • w))
      (kernelFun_pos P i s).le
  rw [hfx]
  exact le_trans hmono (le_csSup hbdd ⟨s, hs, rfl⟩)

set_option linter.unusedVariables false in
lemma matchedDilateOn_smul {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {c : ℝ} (hc : 0 ≤ c) {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ y, 0 ≤ f y) (y : Fin d → ℝ) :
    matchedDilateOn P i w u (fun z => c * f z) y = c * matchedDilateOn P i w u f y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, h1⟩ := matchedDilateOn_exists_mem_cont P i w u
      (f := fun z => c * f z) (continuous_const.mul hf_cont) y
    have hψ : Continuous (fun v : ℝ => kernelFun P i v * weightedErode P w u f (y + v • w)) :=
      (kernelFun_continuous P i).mul
        ((continuous_weightedErode P w u hf_cont).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove ((fun v : ℝ => kernelFun P i v * weightedErode P w u f (y + v • w)) ''
        Set.Icc (-P.LVal i) (P.LVal i)) :=
      (isCompact_Icc.image hψ).bddAbove
    rw [h1, weightedErode_smul P w u hc f,
      show kernelFun P i s * (c * weightedErode P w u f (y + s • w)) =
        c * (kernelFun P i s * weightedErode P w u f (y + s • w)) by ring]
    exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, hs, rfl⟩) hc
  · obtain ⟨s, hs, h2⟩ := matchedDilateOn_exists_mem_cont P i w u hf_cont y
    have hψ : Continuous
        (fun v : ℝ => kernelFun P i v * weightedErode P w u (fun z => c * f z) (y + v • w)) :=
      (kernelFun_continuous P i).mul
        ((continuous_weightedErode P w u (continuous_const.mul hf_cont)).comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    have hbdd : BddAbove ((fun v : ℝ =>
        kernelFun P i v * weightedErode P w u (fun z => c * f z) (y + v • w)) ''
        Set.Icc (-P.LVal i) (P.LVal i)) :=
      (isCompact_Icc.image hψ).bddAbove
    rw [h2,
      show c * (kernelFun P i s * weightedErode P w u f (y + s • w)) =
        kernelFun P i s * weightedErode P w u (fun z => c * f z) (y + s • w) by
          rw [weightedErode_smul P w u hc f]; ring]
    exact le_csSup hbdd ⟨s, hs, rfl⟩

lemma matchedDilateOn_translate {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) (v : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) :
    matchedDilateOn P i w u (fun z => f (z + v)) y = matchedDilateOn P i w u f (y + v) := by
  unfold matchedDilateOn
  simp only [weightedErode_translate, add_right_comm y _ v]

private lemma matchedDilateOn_sub_le_gen {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) (u₁ u₂ : ℝ) {f g : (Fin d → ℝ) → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    {ε : ℝ} (hε : ∀ z, |weightedErode P w u₁ f z - weightedErode P w u₂ g z| ≤ ε)
    (y : Fin d → ℝ) :
    matchedDilateOn P i w u₁ f y - matchedDilateOn P i w u₂ g y ≤ ε := by
  obtain ⟨s, hs, hfx⟩ := matchedDilateOn_exists_mem_cont P i w u₁ hf_cont y
  have hψ : Continuous (fun v : ℝ => kernelFun P i v * weightedErode P w u₂ g (y + v • w)) :=
    (kernelFun_continuous P i).mul
      ((continuous_weightedErode P w u₂ hg_cont).comp
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hbdd : BddAbove ((fun v : ℝ => kernelFun P i v * weightedErode P w u₂ g (y + v • w)) ''
      Set.Icc (-P.LVal i) (P.LVal i)) :=
    (isCompact_Icc.image hψ).bddAbove
  have hgx : kernelFun P i s * weightedErode P w u₂ g (y + s • w) ≤
      matchedDilateOn P i w u₂ g y :=
    le_csSup hbdd ⟨s, hs, rfl⟩
  have hκ_nn : 0 ≤ kernelFun P i s := (kernelFun_pos P i s).le
  have hκ_le : kernelFun P i s ≤ 1 := kernelFun_le_one P i s
  have hdiff : kernelFun P i s * weightedErode P w u₁ f (y + s • w) -
      kernelFun P i s * weightedErode P w u₂ g (y + s • w) ≤ ε := by
    calc
      kernelFun P i s * weightedErode P w u₁ f (y + s • w) -
          kernelFun P i s * weightedErode P w u₂ g (y + s • w)
        = kernelFun P i s *
            (weightedErode P w u₁ f (y + s • w) - weightedErode P w u₂ g (y + s • w)) := by ring
      _ ≤ kernelFun P i s *
            |weightedErode P w u₁ f (y + s • w) - weightedErode P w u₂ g (y + s • w)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hκ_nn
      _ ≤ 1 * ε := mul_le_mul hκ_le (hε _) (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε
  linarith

set_option linter.unusedVariables false in
lemma matchedDilateOn_dist_le {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {f g : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y)
    (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y) {ε : ℝ}
    (hε : ∀ z, |weightedErode P w u f z - weightedErode P w u g z| ≤ ε) (y : Fin d → ℝ) :
    |matchedDilateOn P i w u f y - matchedDilateOn P i w u g y| ≤ ε := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hε' : ∀ z, |weightedErode P w u g z - weightedErode P w u f z| ≤ ε := fun z => by
      rw [abs_sub_comm]
      exact hε z
    linarith [matchedDilateOn_sub_le_gen P i w u u hg_cont hf_cont hε' y]
  · exact matchedDilateOn_sub_le_gen P i w u u hf_cont hg_cont hε y

lemma matchedDilateOn_tendstoUniformly {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) (u₀ : ℝ) :
    TendstoUniformly (fun u y => matchedDilateOn P i w u f y) (matchedDilateOn P i w u₀ f)
      (nhds u₀) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp (weightedErode_tendstoUniformly P w hf u₀))
    (ε / 2) (half_pos hε)] with u hu y
  have hε₁ : ∀ z, |weightedErode P w u₀ f z - weightedErode P w u f z| ≤ ε / 2 := fun z => by
    have h := hu z
    rw [Real.dist_eq] at h
    exact h.le
  have hε₂ : ∀ z, |weightedErode P w u f z - weightedErode P w u₀ f z| ≤ ε / 2 := fun z => by
    rw [abs_sub_comm]
    exact hε₁ z
  have h1 := matchedDilateOn_sub_le_gen P i w u₀ u hf.continuous hf.continuous hε₁ y
  have h2 := matchedDilateOn_sub_le_gen P i w u u₀ hf.continuous hf.continuous hε₂ y
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma mass_matchedDilateOn_continuous {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    Continuous (fun u => mass (matchedDilateOn P i w u f)) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let K_dil : Set (Fin d → ℝ) :=
    tsupport f + (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)
  have hK_dil : IsCompact K_dil :=
    isCompact_matchedDilate_support P i w hf.hasCompactSupport.isCompact
  have hf_supp : ∀ z ∉ tsupport f, f z = 0 := fun z hz =>
    Function.notMem_support.mp fun hs => hz (subset_tsupport f hs)
  exact mass_tendsto_of_tendstoUniformly hK_dil
    (fun u => (admissible_matchedDilateOn P i w u hf).continuous)
    (admissible_matchedDilateOn P i w u₀ hf).continuous
    (fun u => matchedDilateOn_eq_zero_of_compl P i w u (admissible_nonneg hf) hf_supp)
    (matchedDilateOn_eq_zero_of_compl P i w u₀ (admissible_nonneg hf) hf_supp)
    (matchedDilateOn_tendstoUniformly P i w hf u₀)

private lemma sub_one_sub_lt (s : ℕ) (hs : s < M_grid) : M_grid - 1 - s < M_grid := by
  have hM : 0 < M_grid := Nat.zero_lt_of_lt hs
  exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hM zero_lt_one)

private noncomputable def matchedGrid (P : ProfileData) (i : Fin N_grid) (K m : ℕ) : ℝ :=
  if hm : m < M_grid * K then
    let s : ℕ := m / K
    let p : ℕ := m % K
    let j : Fin M_grid :=
      ⟨M_grid - 1 - s, sub_one_sub_lt s (Nat.div_lt_of_lt_mul (by rwa [mul_comm K M_grid]))⟩
    segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))
  else P.LVal i

private lemma matchedGrid_zero (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K) :
    matchedGrid P i K 0 = 0 := by
  have hM : 0 < M_grid := by decide
  have hm : 0 < M_grid * K := Nat.mul_pos hM hK
  unfold matchedGrid
  rw [dite_eq_left hm]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  have hj : (⟨M_grid - 1, by decide⟩ : Fin M_grid).succ = ⟨M_grid, by decide⟩ := by
    rw [Fin.ext_iff, Fin.val_succ]
    decide
  rw [hj, segStart_last]

private lemma matchedGrid_last (P : ProfileData) (i : Fin N_grid) (K : ℕ) :
    matchedGrid P i K (M_grid * K) = P.LVal i := by
  unfold matchedGrid
  exact dite_eq_right (lt_irrefl _)

private lemma matchedGrid_block (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K)
    {s p : ℕ} (hs : s < M_grid) (hp : p ≤ K) :
    matchedGrid P i K (s * K + p) =
      segStart P i (⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ : Fin M_grid).succ +
        (p : ℝ) * (P.ellVal i ⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ / (K : ℝ)) := by
  have hK_pos : 0 < K := hK
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
  rcases hp.eq_or_lt with hp_eq | hp_lt
  · rw [hp_eq]
    have hsum : s * K + K = (s + 1) * K := by ring
    rw [hsum]
    rcases (Nat.succ_le_of_lt hs).eq_or_lt with hs1_eq | hs1_lt
    · change s + 1 = M_grid at hs1_eq
      have hmul : (s + 1) * K = M_grid * K := by rw [hs1_eq]
      rw [hmul, matchedGrid_last]
      have hj0 : (⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ : Fin M_grid).castSucc = 0 := by
        rw [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
        simp only
        omega
      rw [← segStart_zero P i, ← hj0, segStart_castSucc, mul_div_cancel₀ _ hK_ne]
    · have hm : (s + 1) * K < M_grid * K := Nat.mul_lt_mul_of_pos_right hs1_lt hK_pos
      unfold matchedGrid
      rw [dite_eq_left hm]
      dsimp only
      have hdiv : (s + 1) * K / K = s + 1 := by
        rw [← add_zero ((s + 1) * K), mul_comm (s + 1) K, Nat.mul_add_div hK_pos,
          Nat.zero_div, add_zero]
      have hmod : (s + 1) * K % K = 0 := by
        rw [← add_zero ((s + 1) * K), Nat.mul_add_mod', Nat.zero_mod]
      have hs1_div : (s + 1) * K / K < M_grid :=
        Nat.div_lt_of_lt_mul (by rwa [mul_comm K M_grid])
      have hj_eq : (⟨M_grid - 1 - ((s + 1) * K / K), sub_one_sub_lt _ hs1_div⟩ : Fin M_grid).succ =
          (⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ : Fin M_grid).castSucc := by
        rw [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
        simp only [hdiv]
        omega
      simp only [hmod, Nat.cast_zero, zero_mul, add_zero]
      rw [hj_eq, segStart_castSucc, mul_div_cancel₀ _ hK_ne]
  · have hm : s * K + p < M_grid * K := by
      have h1 : s * K + p < s * K + K := Nat.add_lt_add_left hp_lt (s * K)
      have h2 : s * K + K = (s + 1) * K := by ring
      have h3 : (s + 1) * K ≤ M_grid * K := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hs)
      omega
    unfold matchedGrid
    rw [dite_eq_left hm]
    dsimp only
    have hdiv : (s * K + p) / K = s := by
      rw [mul_comm s K, Nat.mul_add_div hK_pos, Nat.div_eq_of_lt hp_lt, add_zero]
    have hmod : (s * K + p) % K = p := by
      rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hp_lt]
    have hs_div : (s * K + p) / K < M_grid :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm K M_grid])
    have hj_eq : (⟨M_grid - 1 - ((s * K + p) / K), sub_one_sub_lt _ hs_div⟩ : Fin M_grid) =
        ⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ := by
      rw [Fin.ext_iff]
      simp only [hdiv]
    rw [hmod, hj_eq]

private lemma matchedGrid_step (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K)
    {m : ℕ} (hm : m < M_grid * K) :
    0 ≤ matchedGrid P i K (m + 1) - matchedGrid P i K m ∧
      matchedGrid P i K (m + 1) - matchedGrid P i K m ≤ P.LVal i / (K : ℝ) := by
  have hm' : m < K * M_grid := by rwa [mul_comm] at hm
  set s := m / K
  set p := m % K
  have hs : s < M_grid := Nat.div_lt_of_lt_mul hm'
  have hp : p < K := Nat.mod_lt m hK
  have hm_eq : m = s * K + p := by
    have h := Nat.div_add_mod m K
    dsimp only [s, p]
    linarith
  have hm1_eq : m + 1 = s * K + (p + 1) := by omega
  rw [hm1_eq, hm_eq, matchedGrid_block P i hK hs hp.le,
    matchedGrid_block P i hK hs (Nat.succ_le_of_lt hp)]
  let j : Fin M_grid := ⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩
  have hdiff :
      (segStart P i j.succ + ((p + 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) -
        (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) =
      P.ellVal i j / (K : ℝ) := by
    push_cast
    ring
  rw [hdiff]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hell_nn : 0 ≤ P.ellVal i j := ellVal_nonneg P i j
  have hell_le : P.ellVal i j ≤ P.LVal i := by
    change P.ellVal i j ≤ ∑ x : Fin M_grid, P.ellVal i x
    exact Finset.single_le_sum (fun x _ => ellVal_nonneg P i x) (Finset.mem_univ j)
  refine ⟨div_nonneg hell_nn hK_pos.le, ?_⟩
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hell_le (inv_nonneg.mpr hK_pos.le)

private lemma matchedGrid_mono (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K) :
    ∀ m₁ m₂, m₁ ≤ m₂ → m₂ ≤ M_grid * K →
      matchedGrid P i K m₁ ≤ matchedGrid P i K m₂ := by
  intro m₁ m₂ h₁₂ hm₂
  induction m₂ with
  | zero =>
      have : m₁ = 0 := by omega
      rw [this]
  | succ m₂ ih =>
      rcases h₁₂.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hle := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_lt hm₂)
        have hstep := (matchedGrid_step P i hK hm₂).1
        linarith

private lemma matchedGrid_mem_Icc (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K)
    {m : ℕ} (hm : m ≤ M_grid * K) :
    matchedGrid P i K m ∈ Set.Icc (0 : ℝ) (P.LVal i) := by
  constructor
  · rw [← matchedGrid_zero P i hK]
    exact matchedGrid_mono P i hK 0 m (Nat.zero_le m) hm
  · rw [← matchedGrid_last P i K]
    exact matchedGrid_mono P i hK m (M_grid * K) hm le_rfl

private lemma matchedGrid_approx (P : ProfileData) (i : Fin N_grid) {K : ℕ} (hK : 1 ≤ K)
    {s : ℝ} (hs : s ∈ Set.Icc (-P.LVal i) (P.LVal i)) :
    ∃ m ≤ M_grid * K, ∃ t : ℝ, (t = matchedGrid P i K m ∨ t = -matchedGrid P i K m) ∧
      t ∈ Set.Icc (-P.LVal i) (P.LVal i) ∧ |s - t| ≤ P.LVal i / (K : ℝ) := by
  have hnonneg_approx : ∀ x ∈ Set.Icc (0 : ℝ) (P.LVal i),
      ∃ m ≤ M_grid * K, matchedGrid P i K m ∈ Set.Icc (0 : ℝ) (P.LVal i) ∧
        |x - matchedGrid P i K m| ≤ P.LVal i / (K : ℝ) := by
    intro x hx
    let S : Finset ℕ := (Finset.range (M_grid * K + 1)).filter (fun m => matchedGrid P i K m ≤ x)
    have h0_mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.succ_pos _, by rw [matchedGrid_zero P i hK]; exact hx.1⟩
    let m := S.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S := S.max'_mem ⟨0, h0_mem⟩
    simp only [S, Finset.mem_filter, Finset.mem_range] at hm_mem
    have hm_le : m ≤ M_grid * K := Nat.lt_succ_iff.mp hm_mem.1
    have ham_le_x : matchedGrid P i K m ≤ x := hm_mem.2
    have ham_Icc : matchedGrid P i K m ∈ Set.Icc (0 : ℝ) (P.LVal i) :=
      matchedGrid_mem_Icc P i hK hm_le
    refine ⟨m, hm_le, ham_Icc, ?_⟩
    rcases hm_le.eq_or_lt with hm_eq | hm_lt
    · rw [hm_eq, matchedGrid_last] at ham_le_x ⊢
      have hxeq : x = P.LVal i := le_antisymm hx.2 ham_le_x
      rw [hxeq, sub_self, abs_zero]
      exact div_nonneg (LVal_nonneg P i) (Nat.cast_nonneg K)
    · have hm1_not : m + 1 ∉ S := fun hmem =>
        not_le_of_gt (Nat.lt_succ_self m) (S.le_max' (m + 1) hmem)
      simp only [S, Finset.mem_filter, Finset.mem_range, not_and] at hm1_not
      have hx_lt : x < matchedGrid P i K (m + 1) :=
        lt_of_not_ge (hm1_not (Nat.lt_succ_of_le (Nat.succ_le_of_lt hm_lt)))
      have hstep := (matchedGrid_step P i hK hm_lt).2
      rw [abs_of_nonneg (sub_nonneg.mpr ham_le_x)]
      linarith
  rcases le_total 0 s with hs0 | hs0
  · obtain ⟨m, hm, ham_Icc, hdist⟩ := hnonneg_approx s ⟨hs0, hs.2⟩
    exact ⟨m, hm, matchedGrid P i K m, Or.inl rfl,
      ⟨by linarith [LVal_nonneg P i, ham_Icc.1], ham_Icc.2⟩, hdist⟩
  · obtain ⟨m, hm, ham_Icc, hdist⟩ := hnonneg_approx (-s) ⟨by linarith, by linarith [hs.1]⟩
    refine ⟨m, hm, -matchedGrid P i K m, Or.inr rfl,
      ⟨by linarith [ham_Icc.2], by linarith [LVal_nonneg P i, ham_Icc.1]⟩, ?_⟩
    rw [show s - -matchedGrid P i K m = -(-s - matchedGrid P i K m) by ring, abs_neg]
    exact hdist

private lemma sum_Icc_mul {α : Type*} [AddCommMonoid α] (K : ℕ) (hK : 1 ≤ K) (F : ℕ → α) :
    ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 (M * K), F m =
      ∑ s ∈ Finset.range M, ∑ p ∈ Finset.Icc 1 K, F (s * K + p)
  | 0 => by
      simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
      have h0 : Finset.Icc 1 0 = ∅ := by decide
      rw [h0, Finset.sum_empty]
  | M + 1 => by
      have hmul : (M + 1) * K = M * K + K := by ring
      have hunion : Finset.Icc 1 ((M + 1) * K) =
          Finset.Icc 1 (M * K) ∪ Finset.Icc (M * K + 1) ((M + 1) * K) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_union]
        rw [hmul]
        have : 1 ≤ K := hK
        omega
      have hdisj : Disjoint (Finset.Icc 1 (M * K)) (Finset.Icc (M * K + 1) ((M + 1) * K)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_Icc] at hm1 hm2
        omega
      have himg : Finset.Icc (M * K + 1) ((M + 1) * K) =
          (Finset.Icc 1 K).image (fun p => M * K + p) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image]
        rw [hmul]
        constructor
        · rintro ⟨hm1, hm2⟩
          refine ⟨m - M * K, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
          omega
      rw [hunion, Finset.sum_union hdisj, sum_Icc_mul K hK F M, himg,
        Finset.sum_image (fun p₁ _ p₂ _ h => by omega), Finset.sum_range_succ]

private lemma sum_range_rev_M (Ψ : Fin M_grid → ℝ) :
    ∑ s ∈ Finset.range M_grid,
      (if hs : s < M_grid then Ψ ⟨M_grid - 1 - s, sub_one_sub_lt s hs⟩ else 0) =
    ∑ j : Fin M_grid, Ψ j := by
  let φ : ℕ → Fin M_grid := fun s => ⟨M_grid - 1 - min s (M_grid - 1), by
    have : 0 < M_grid := by decide
    omega⟩
  have himg : (Finset.range M_grid).image φ = Finset.univ := by
    ext j
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    refine ⟨M_grid - 1 - (j : ℕ), by have := j.isLt; omega, ?_⟩
    rw [Fin.ext_iff]
    dsimp only [φ]
    have hj := j.isLt
    rw [min_eq_left (by omega)]
    omega
  have hinj : ∀ s₁ ∈ Finset.range M_grid, ∀ s₂ ∈ Finset.range M_grid, φ s₁ = φ s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_range] at hs₁ hs₂
    rw [Fin.ext_iff] at heq
    dsimp only [φ] at heq
    rw [min_eq_left (by omega), min_eq_left (by omega)] at heq
    omega
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s < M_grid := Finset.mem_range.mp hs
  rw [dite_eq_left hs']
  congr 1
  rw [Fin.ext_iff]
  dsimp only [φ]
  rw [min_eq_left (by omega)]

private lemma continuous_finset_sum_fun {d : ℕ} {ι : Type*} (S : Finset ι)
    {T : ι → (Fin d → ℝ) → ℝ} (hT : ∀ m ∈ S, Continuous (T m)) :
    Continuous (fun y => ∑ m ∈ S, T m y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a S ha ih =>
      have h1 : (fun y => ∑ m ∈ insert a S, T m y) = fun y => T a y + ∑ m ∈ S, T m y := by
        ext y
        exact Finset.sum_insert ha
      rw [h1]
      exact (hT a (Finset.mem_insert_self a S)).add
        (ih fun m hm => hT m (Finset.mem_insert_of_mem hm))

private lemma integrable_finset_sum_fun {d : ℕ} {ι : Type*} (S : Finset ι)
    {T : ι → (Fin d → ℝ) → ℝ} (hT : ∀ m ∈ S, Integrable (T m)) :
    Integrable (fun y => ∑ m ∈ S, T m y) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using admissible_integrable (admissible_zero d)
  | @insert a S ha ih =>
      have h1 : (fun y => ∑ m ∈ insert a S, T m y) = fun y => T a y + ∑ m ∈ S, T m y := by
        ext y
        exact Finset.sum_insert ha
      rw [h1]
      exact (hT a (Finset.mem_insert_self a S)).add
        (ih fun m hm => hT m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_fun {d : ℕ} {ι : Type*} (S : Finset ι)
    {T : ι → (Fin d → ℝ) → ℝ} (hT : ∀ m ∈ S, Integrable (T m)) :
    (∫ y : Fin d → ℝ, ∑ m ∈ S, T m y) = ∑ m ∈ S, ∫ y : Fin d → ℝ, T m y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | @insert a S ha ih =>
      have h1 : (fun y => ∑ m ∈ insert a S, T m y) = fun y => T a y + ∑ m ∈ S, T m y := by
        ext y
        exact Finset.sum_insert ha
      rw [h1, integral_add (hT a (Finset.mem_insert_self a S))
        (integrable_finset_sum_fun S fun m hm => hT m (Finset.mem_insert_of_mem hm)),
        ih fun m hm => hT m (Finset.mem_insert_of_mem hm), Finset.sum_insert ha]

private lemma mul_max_zero {c x : ℝ} (hc : 0 ≤ c) : max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx), max_eq_right hx, mul_zero]
  · rw [max_eq_left (mul_nonneg hc hx), max_eq_left hx]

private lemma block_integral_eq {d : ℕ} (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ p ∈ Finset.Icc 1 K,
        ∫ y : Fin d → ℝ,
          max (kernelFun P i (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) *
                g (y + (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) • v) -
              kernelFun P i (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) *
                g (y + (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) • v))
            0 =
      if P.ellVal i j = 0 then 0
      else P.cVal i j *
        (forwardDiff (rGrid j) v g (P.ellVal i j / (K : ℝ)) /
          expQuot (rGrid j) (P.ellVal i j / (K : ℝ))) := by
  by_cases hell : P.ellVal i j = 0
  · rw [ite_eq_left hell]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [hell, zero_div, mul_zero, sub_self, max_self, integral_zero]
  · rw [ite_eq_right hell]
    have hell_pos : 0 < P.ellVal i j := lt_of_le_of_ne (ellVal_nonneg P i j) (Ne.symm hell)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    let h : ℝ := P.ellVal i j / (K : ℝ)
    have hh_pos : 0 < h := div_pos hell_pos hK_pos
    have hKh : (K : ℝ) * h = P.ellVal i j := mul_div_cancel₀ _ hK_pos.ne'
    let t_of : ℕ → ℝ := fun q => segStart P i j.succ + (q : ℝ) * h
    have ht_mem : ∀ q ≤ K, t_of q ∈ Set.Icc (segStart P i j.succ) (segStart P i j.castSucc) := by
      intro q hq
      dsimp only [t_of]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg q) hh_pos.le)
      · rw [segStart_castSucc P i j]
        have hqK : (q : ℝ) * h ≤ (K : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hh_pos.le
        linarith [hKh]
    have hterm : ∀ p ∈ Finset.Icc 1 K,
        (∫ y : Fin d → ℝ,
          max (kernelFun P i (t_of p) * g (y + (t_of p) • v) -
              kernelFun P i (t_of (p - 1)) * g (y + (t_of (p - 1)) • v)) 0) =
        (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h)) *
          forwardDiff (rGrid j) v g h := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpK : p ≤ K := (Finset.mem_Icc.mp hp).2
      have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
        rw [show p = (p - 1) + 1 by omega]
        push_cast
        ring
      have hκ1 : kernelFun P i (t_of (p - 1)) =
          (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h)) := by
        rw [kernelFun_on_segment P i j (ht_mem (p - 1) (by omega))]
        dsimp only [t_of]
        ring_nf
      have hκ2 : kernelFun P i (t_of p) =
          (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h)) *
            Real.exp (-rGrid j * h) := by
        rw [kernelFun_on_segment P i j (ht_mem p hpK)]
        dsimp only [t_of]
        rw [add_sub_cancel_left, hp_cast,
          show -rGrid j * ((((p - 1 : ℕ) : ℝ) + 1) * h) =
            -rGrid j * (((p - 1 : ℕ) : ℝ) * h) + (-rGrid j * h) by ring,
          Real.exp_add]
        ring
      let c_jp : ℝ := (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h))
      have hc_nn : 0 ≤ c_jp :=
        mul_nonneg (sub_nonneg.mpr (hExt_lt_one P i j.succ).le) (Real.exp_nonneg _)
      have ht_shift : t_of p = t_of (p - 1) + h := by
        dsimp only [t_of]
        rw [hp_cast]
        ring
      let Δg : (Fin d → ℝ) → ℝ := fun z => max (Real.exp (-rGrid j * h) * g (z + h • v) - g z) 0
      have hpt : ∀ y : Fin d → ℝ,
          max (kernelFun P i (t_of p) * g (y + (t_of p) • v) -
              kernelFun P i (t_of (p - 1)) * g (y + (t_of (p - 1)) • v)) 0 =
            c_jp * Δg (y + (t_of (p - 1)) • v) := by
        intro y
        have harg : y + (t_of p) • v = (y + (t_of (p - 1)) • v) + h • v := by
          rw [ht_shift, add_smul, add_assoc]
        rw [hκ1, hκ2, harg]
        change max (c_jp * Real.exp (-rGrid j * h) * g ((y + (t_of (p - 1)) • v) + h • v) -
            c_jp * g (y + (t_of (p - 1)) • v)) 0 = _
        rw [show c_jp * Real.exp (-rGrid j * h) * g ((y + (t_of (p - 1)) • v) + h • v) -
            c_jp * g (y + (t_of (p - 1)) • v) =
          c_jp * (Real.exp (-rGrid j * h) * g ((y + (t_of (p - 1)) • v) + h • v) -
            g (y + (t_of (p - 1)) • v)) by ring, mul_max_zero hc_nn]
      have hcongr :
          (∫ y : Fin d → ℝ,
            max (kernelFun P i (t_of p) * g (y + (t_of p) • v) -
                kernelFun P i (t_of (p - 1)) * g (y + (t_of (p - 1)) • v)) 0) =
          ∫ y : Fin d → ℝ, c_jp * Δg (y + (t_of (p - 1)) • v) :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
      rw [hcongr, integral_const_mul, integral_add_right_eq_self Δg ((t_of (p - 1)) • v)]
      rfl
    calc
      ∑ p ∈ Finset.Icc 1 K,
          ∫ y : Fin d → ℝ,
            max (kernelFun P i (t_of p) * g (y + (t_of p) • v) -
                kernelFun P i (t_of (p - 1)) * g (y + (t_of (p - 1)) • v)) 0
        = ∑ p ∈ Finset.Icc 1 K,
            (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h)) *
              forwardDiff (rGrid j) v g h := Finset.sum_congr rfl hterm
      _ = (1 - P.hExt i j.succ) *
            (∑ p ∈ Finset.Icc 1 K, Real.exp (-rGrid j * (((p - 1 : ℕ) : ℝ) * h))) *
            forwardDiff (rGrid j) v g h := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (1 - P.hExt i j.succ) * (expQuot (rGrid j) (P.ellVal i j) / expQuot (rGrid j) h) *
            forwardDiff (rGrid j) v g h := by
          rw [geom_sum_exp (rGrid j) h (rGrid_pos j) hh_pos K, hKh]
      _ = ((1 - P.hExt i j.succ) * expQuot (rGrid j) (P.ellVal i j)) *
            (forwardDiff (rGrid j) v g h / expQuot (rGrid j) h) := by ring
      _ = P.cVal i j * (forwardDiff (rGrid j) v g h / expQuot (rGrid j) h) := by
          unfold expQuot
          rw [matched_dilation_coeff_id P i j]

private lemma tendsto_const_div_nat_add_one {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun k : ℕ => a / ((k : ℝ) + 1)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Filter.Eventually.of_forall fun k => div_pos ha (by positivity))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt (div_pos hε ha)
  refine ⟨M, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos ha (by positivity))]
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
  calc
    a / ((k : ℝ) + 1) = a * (1 / ((k : ℝ) + 1)) := div_eq_mul_one_div _ _
    _ ≤ a * (1 / ((M : ℝ) + 1)) := mul_le_mul_of_nonneg_left hle ha.le
    _ < a * (ε / a) := mul_lt_mul_of_pos_left hM ha
    _ = ε := mul_div_cancel₀ ε ha.ne'

private lemma block_tendsto {d : ℕ} (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (v : Fin d → ℝ) {g : (Fin d → ℝ) → ℝ} (hg : Admissible g) :
    Filter.Tendsto
      (fun k : ℕ =>
        if P.ellVal i j = 0 then 0
        else P.cVal i j *
          (forwardDiff (rGrid j) v g (P.ellVal i j / ((k + 1 : ℕ) : ℝ)) /
            expQuot (rGrid j) (P.ellVal i j / ((k + 1 : ℕ) : ℝ))))
      Filter.atTop (nhds (P.cVal i j * oneSidedVar (rGrid j) v g)) := by
  by_cases hell : P.ellVal i j = 0
  · have hc0 : P.cVal i j = 0 := (ellVal_eq_zero_iff P i j).mp hell
    simp only [ite_eq_left hell, hc0, zero_mul]
    exact tendsto_const_nhds
  · have hell_pos : 0 < P.ellVal i j := lt_of_le_of_ne (ellVal_nonneg P i j) (Ne.symm hell)
    simp only [ite_eq_right hell]
    have hlim : Filter.Tendsto (fun k : ℕ =>
        forwardDiff (rGrid j) v g (P.ellVal i j / ((k : ℝ) + 1)) /
          expQuot (rGrid j) (P.ellVal i j / ((k : ℝ) + 1)))
        Filter.atTop (nhds (oneSidedVar (rGrid j) v g)) :=
      (forwardDiff_div_expQuot_tendsto (rGrid_pos j) v hg).comp
        (tendsto_const_div_nat_add_one hell_pos)
    have hmul := (tendsto_const_nhds (x := P.cVal i j)).mul hlim
    refine hmul.congr fun k => ?_
    push_cast
    rfl

lemma mass_matchedDilateOn_eq {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (matchedDilateOn P i w u f) =
      erosionMass P w f u +
        ∑ j : Fin M_grid, P.cVal i j * symmVar (rGrid j) w (weightedErode P w u f) := by
  let g : (Fin d → ℝ) → ℝ := weightedErode P w u f
  have hg_adm : Admissible g := admissible_weightedErode P w u hf
  let K_f : Set (Fin d → ℝ) := tsupport f
  have hK_f : IsCompact K_f := hf.hasCompactSupport.isCompact
  have hf_supp : ∀ z ∉ K_f, f z = 0 := fun z hz =>
    Function.notMem_support.mp fun hs => hz (subset_tsupport f hs)
  have hg_supp : ∀ z ∉ K_f, g z = 0 :=
    weightedErode_eq_zero_of_compl P w u (admissible_nonneg hf) hf_supp
  let K_dil : Set (Fin d → ℝ) :=
    K_f + (fun s : ℝ => (-s) • w) '' Set.Icc (-P.LVal i) (P.LVal i)
  have hK_dil : IsCompact K_dil := isCompact_matchedDilate_support P i w hK_f
  have hg_zero_outside : ∀ y ∉ K_dil, ∀ t ∈ Set.Icc (-P.LVal i) (P.LVal i), g (y + t • w) = 0 := by
    intro y hy t ht
    refine hg_supp _ fun hmem => hy ?_
    refine Set.mem_add.mpr ⟨y + t • w, hmem, (-t) • w, ⟨t, ht, rfl⟩, ?_⟩
    rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
  let Φ : (Fin d → ℝ) → ℝ → ℝ := fun y s => kernelFun P i s * g (y + s • w)
  have hΦ_neg : ∀ y t, Φ y (-t) = kernelFun P i t * g (y + t • (-w)) := by
    intro y t
    dsimp only [Φ]
    rw [kernelFun_even P i t, neg_smul, smul_neg]
  have hΦ_zero : ∀ y, Φ y 0 = g y := fun y => by
    dsimp only [Φ]
    rw [kernelFun_zero P i, zero_smul, add_zero, one_mul]
  let G : ℕ → (Fin d → ℝ) → ℝ := fun k y =>
    (Finset.range (M_grid * (k + 1) + 1)).sup' Finset.nonempty_range_add_one
      (fun m => max (Φ y (matchedGrid P i (k + 1) m)) (Φ y (-matchedGrid P i (k + 1) m)))
  let T_pos : ℕ → ℕ → (Fin d → ℝ) → ℝ := fun k m y =>
    max (Φ y (matchedGrid P i (k + 1) m) - Φ y (matchedGrid P i (k + 1) (m - 1))) 0
  let T_neg : ℕ → ℕ → (Fin d → ℝ) → ℝ := fun k m y =>
    max (Φ y (-matchedGrid P i (k + 1) m) - Φ y (-matchedGrid P i (k + 1) (m - 1))) 0
  have h_tel : ∀ k y,
      G k y - g y =
        ∑ m ∈ Finset.Icc 1 (M_grid * (k + 1)), T_pos k m y +
        ∑ m ∈ Finset.Icc 1 (M_grid * (k + 1)), T_neg k m y := by
    intro k y
    have hlc : LogConcaveOn
        (Set.Icc (-matchedGrid P i (k + 1) (M_grid * (k + 1)))
          (matchedGrid P i (k + 1) (M_grid * (k + 1)))) (Φ y) :=
      logConcave_mono_set (Set.subset_univ _)
        (logConcave_iff_univ.mp
          (logConcave_mul (kernelFun_logConcave P i) (logConcave_comp_ray y w hg_adm.logConcave)))
    have h := two_sided_logConcave_telescope (matchedGrid_zero P i (by omega))
      (matchedGrid_mono P i (by omega)) hlc
    rwa [hΦ_zero y] at h
  have hT_cont : ∀ k m, Continuous (T_pos k m) ∧ Continuous (T_neg k m) := fun k m => by
    have hΦc : ∀ s : ℝ, Continuous (fun y => Φ y s) := fun s =>
      continuous_const.mul (hg_adm.continuous.comp (continuous_id.add continuous_const))
    constructor
    · exact ((hΦc _).sub (hΦc _)).max continuous_const
    · exact ((hΦc _).sub (hΦc _)).max continuous_const
  have hT_supp : ∀ k, ∀ m ≤ M_grid * (k + 1), ∀ y ∉ K_dil,
      T_pos k m y = 0 ∧ T_neg k m y = 0 := by
    intro k m hm y hy
    have hm1_Icc := matchedGrid_mem_Icc P i (by omega) hm
    have hm0_Icc := matchedGrid_mem_Icc P i (by omega) (le_trans (Nat.sub_le m 1) hm)
    have ha1_in : matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
      ⟨by linarith [LVal_nonneg P i, hm1_Icc.1], hm1_Icc.2⟩
    have ha0_in : matchedGrid P i (k + 1) (m - 1) ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
      ⟨by linarith [LVal_nonneg P i, hm0_Icc.1], hm0_Icc.2⟩
    have hna1_in : -matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
      ⟨by linarith [hm1_Icc.2], by linarith [LVal_nonneg P i, hm1_Icc.1]⟩
    have hna0_in : -matchedGrid P i (k + 1) (m - 1) ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
      ⟨by linarith [hm0_Icc.2], by linarith [LVal_nonneg P i, hm0_Icc.1]⟩
    constructor
    · dsimp only [T_pos, Φ]
      rw [hg_zero_outside y hy _ ha1_in, hg_zero_outside y hy _ ha0_in]
      simp
    · dsimp only [T_neg, Φ]
      rw [hg_zero_outside y hy _ hna1_in, hg_zero_outside y hy _ hna0_in]
      simp
  have hT_int : ∀ k, ∀ m ∈ Finset.Icc 1 (M_grid * (k + 1)),
      Integrable (T_pos k m) ∧ Integrable (T_neg k m) := fun k m hm => by
    have hm_le : m ≤ M_grid * (k + 1) := (Finset.mem_Icc.mp hm).2
    constructor
    · exact (hT_cont k m).1.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK_dil fun y hy => (hT_supp k m hm_le y hy).1)
    · exact (hT_cont k m).2.integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK_dil fun y hy => (hT_supp k m hm_le y hy).2)
  have hG_cont : ∀ k, Continuous (G k) := fun k => by
    have heq : G k = fun y => g y +
        (∑ m ∈ Finset.Icc 1 (M_grid * (k + 1)), T_pos k m y +
          ∑ m ∈ Finset.Icc 1 (M_grid * (k + 1)), T_neg k m y) := by
      ext y
      linarith [h_tel k y]
    rw [heq]
    exact hg_adm.continuous.add
      ((continuous_finset_sum_fun _ fun m _ => (hT_cont k m).1).add
        (continuous_finset_sum_fun _ fun m _ => (hT_cont k m).2))
  have hG_supp : ∀ k, ∀ y ∉ K_dil, G k y = 0 := fun k y hy => by
    have hzero : ∀ m ∈ Finset.range (M_grid * (k + 1) + 1),
        max (Φ y (matchedGrid P i (k + 1) m)) (Φ y (-matchedGrid P i (k + 1) m)) = 0 := by
      intro m hm
      have hm_le : m ≤ M_grid * (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_Icc := matchedGrid_mem_Icc P i (by omega) hm_le
      have ha_in : matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
        ⟨by linarith [LVal_nonneg P i, hm_Icc.1], hm_Icc.2⟩
      have hna_in : -matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
        ⟨by linarith [hm_Icc.2], by linarith [LVal_nonneg P i, hm_Icc.1]⟩
      dsimp only [Φ]
      rw [hg_zero_outside y hy _ ha_in, hg_zero_outside y hy _ hna_in, mul_zero, mul_zero, max_self]
    dsimp only [G]
    refine le_antisymm (Finset.sup'_le _ _ fun m hm => (hzero m hm).le) ?_
    have h0 : 0 ∈ Finset.range (M_grid * (k + 1) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    simpa only [hzero 0 h0] using
      (Finset.range (M_grid * (k + 1) + 1)).le_sup'
        (fun m => max (Φ y (matchedGrid P i (k + 1) m)) (Φ y (-matchedGrid P i (k + 1) m))) h0
  have hG_int : ∀ k, Integrable (G k) := fun k =>
    (hG_cont k).integrable_of_hasCompactSupport (HasCompactSupport.intro hK_dil (hG_supp k))
  let q := matchedDilateOn P i w u f
  have hq_adm := admissible_matchedDilateOn P i w u hf
  have hq_supp : ∀ y ∉ K_dil, q y = 0 :=
    matchedDilateOn_eq_zero_of_compl P i w u (admissible_nonneg hf) hf_supp
  have hunif : TendstoUniformly G q Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let Ψ : (Fin d → ℝ) × ℝ → ℝ := fun p => Φ p.1 p.2
    have hΨ_cont : Continuous Ψ :=
      ((kernelFun_continuous P i).comp continuous_snd).mul
        (hg_adm.continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const)))
    have huc : UniformContinuousOn Ψ (K_dil ×ˢ Set.Icc (-P.LVal i) (P.LVal i)) :=
      (hK_dil.prod isCompact_Icc).uniformContinuousOn_of_continuous hΨ_cont.continuousOn
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    have hL_pos : 0 < P.LVal i + 1 := by linarith [LVal_nonneg P i]
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (div_pos hδ hL_pos)
    rw [Filter.eventually_atTop]
    refine ⟨k₀, fun k hk y => ?_⟩
    by_cases hy : y ∈ K_dil
    · have hG_le_q : G k y ≤ q y := by
        dsimp only [G]
        apply Finset.sup'_le
        intro m hm
        have hm_le : m ≤ M_grid * (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hm_Icc := matchedGrid_mem_Icc P i (by omega) hm_le
        have ha_in : matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
          ⟨by linarith [LVal_nonneg P i, hm_Icc.1], hm_Icc.2⟩
        have hna_in : -matchedGrid P i (k + 1) m ∈ Set.Icc (-P.LVal i) (P.LVal i) :=
          ⟨by linarith [hm_Icc.2], by linarith [LVal_nonneg P i, hm_Icc.1]⟩
        have hψ : Continuous (fun s : ℝ => Φ y s) :=
          (kernelFun_continuous P i).mul
            (hg_adm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
        have hbdd : BddAbove ((fun s : ℝ => Φ y s) '' Set.Icc (-P.LVal i) (P.LVal i)) :=
          (isCompact_Icc.image hψ).bddAbove
        exact max_le (le_csSup hbdd ⟨_, ha_in, rfl⟩) (le_csSup hbdd ⟨_, hna_in, rfl⟩)
      have hq_lt_G : q y < G k y + ε := by
        obtain ⟨s, hs, hqs⟩ := matchedDilateOn_exists_mem P i w u hf y
        obtain ⟨m, hm, t, ht_or, ht_in, ht_dist⟩ :=
          matchedGrid_approx P i (by omega : 1 ≤ k + 1) hs
        have hstep_lt : P.LVal i / ((k + 1 : ℕ) : ℝ) < δ := by
          push_cast
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk)
          calc
            P.LVal i / ((k : ℝ) + 1) = P.LVal i * (1 / ((k : ℝ) + 1)) := div_eq_mul_one_div _ _
            _ ≤ (P.LVal i + 1) * (1 / ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ ≤ (P.LVal i + 1) * (1 / ((k₀ : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left h1 hL_pos.le
            _ < (P.LVal i + 1) * (δ / (P.LVal i + 1)) :=
                mul_lt_mul_of_pos_left hk₀ hL_pos
            _ = δ := mul_div_cancel₀ δ hL_pos.ne'
        have hdist_prod : dist (y, s) (y, t) < δ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact max_lt hδ (lt_of_le_of_lt ht_dist hstep_lt)
        have hΨ_close : |Ψ (y, s) - Ψ (y, t)| < ε / 2 := by
          have h := hδ_spec (y, s) ⟨hy, hs⟩ (y, t) ⟨hy, ht_in⟩ hdist_prod
          rwa [Real.dist_eq] at h
        have hΦ_le_G : Φ y t ≤ G k y := by
          have hm_mem : m ∈ Finset.range (M_grid * (k + 1) + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
          have hmax_le : Φ y t ≤
              max (Φ y (matchedGrid P i (k + 1) m)) (Φ y (-matchedGrid P i (k + 1) m)) := by
            rcases ht_or with rfl | rfl
            · exact le_max_left _ _
            · exact le_max_right _ _
          exact le_trans hmax_le ((Finset.range (M_grid * (k + 1) + 1)).le_sup'
            (fun n => max (Φ y (matchedGrid P i (k + 1) n)) (Φ y (-matchedGrid P i (k + 1) n)))
            hm_mem)
        have h1 : Ψ (y, s) - Ψ (y, t) < ε / 2 := (abs_lt.mp hΨ_close).2
        change q y = Ψ (y, s) at hqs
        change Ψ (y, t) ≤ G k y at hΦ_le_G
        linarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · rw [hq_supp y hy, hG_supp k y hy, dist_self]
      exact hε
  have hmass_lim : Filter.Tendsto (fun k => mass (G k) - mass g) Filter.atTop
      (nhds (mass q - mass g)) :=
    (mass_tendsto_of_tendstoUniformly hK_dil hG_cont hq_adm.continuous hG_supp hq_supp hunif).sub
      tendsto_const_nhds
  have hmass_eq : ∀ k : ℕ,
      mass (G k) - mass g =
        ∑ j : Fin M_grid,
          ((if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) w g (P.ellVal i j / ((k + 1 : ℕ) : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / ((k + 1 : ℕ) : ℝ)))) +
           (if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) (-w) g (P.ellVal i j / ((k + 1 : ℕ) : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / ((k + 1 : ℕ) : ℝ))))) := by
    intro k
    let K := k + 1
    have hK : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le k)
    have hsum_pos_int : Integrable (fun y => ∑ m ∈ Finset.Icc 1 (M_grid * K), T_pos k m y) :=
      integrable_finset_sum_fun _ fun m hm => (hT_int k m hm).1
    have hsum_neg_int : Integrable (fun y => ∑ m ∈ Finset.Icc 1 (M_grid * K), T_neg k m y) :=
      integrable_finset_sum_fun _ fun m hm => (hT_int k m hm).2
    have h_split_y : mass (G k) - mass g =
        (∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_pos k m y) +
        (∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_neg k m y) := by
      calc
        mass (G k) - mass g
          = (∫ y : Fin d → ℝ, G k y) - ∫ y : Fin d → ℝ, g y := rfl
        _ = ∫ y : Fin d → ℝ, (G k y - g y) := (integral_sub (hG_int k) (admissible_integrable hg_adm)).symm
        _ = ∫ y : Fin d → ℝ,
              (∑ m ∈ Finset.Icc 1 (M_grid * K), T_pos k m y +
                ∑ m ∈ Finset.Icc 1 (M_grid * K), T_neg k m y) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y => h_tel k y)
        _ = (∫ y : Fin d → ℝ, ∑ m ∈ Finset.Icc 1 (M_grid * K), T_pos k m y) +
              (∫ y : Fin d → ℝ, ∑ m ∈ Finset.Icc 1 (M_grid * K), T_neg k m y) :=
            integral_add hsum_pos_int hsum_neg_int
        _ = (∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_pos k m y) +
              (∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_neg k m y) := by
            rw [integral_finset_sum_fun _ fun m hm => (hT_int k m hm).1,
              integral_finset_sum_fun _ fun m hm => (hT_int k m hm).2]
    have hpos_blocks :
        ∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_pos k m y =
          ∑ j : Fin M_grid,
            if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) w g (P.ellVal i j / (K : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / (K : ℝ))) := by
      rw [sum_Icc_mul K hK (fun m => ∫ y : Fin d → ℝ, T_pos k m y) M_grid]
      rw [← sum_range_rev_M]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s < M_grid := Finset.mem_range.mp hs
      rw [dite_eq_left hs']
      let j : Fin M_grid := ⟨M_grid - 1 - s, sub_one_sub_lt s hs'⟩
      have hcongr_p :
          ∑ p ∈ Finset.Icc 1 K, ∫ y : Fin d → ℝ, T_pos k (s * K + p) y =
          ∑ p ∈ Finset.Icc 1 K, ∫ y : Fin d → ℝ,
            max (kernelFun P i (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) *
                  g (y + (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) • w) -
                kernelFun P i (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) *
                  g (y + (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) • w))
              0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpK : p ≤ K := (Finset.mem_Icc.mp hp).2
        have hsub : s * K + p - 1 = s * K + (p - 1) := by omega
        dsimp only [T_pos, Φ]
        rw [hsub, matchedGrid_block P i hK hs' hpK, matchedGrid_block P i hK hs' (by omega)]
      rw [hcongr_p]
      exact block_integral_eq P i j w g hK
    have hneg_blocks :
        ∑ m ∈ Finset.Icc 1 (M_grid * K), ∫ y : Fin d → ℝ, T_neg k m y =
          ∑ j : Fin M_grid,
            if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) (-w) g (P.ellVal i j / (K : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / (K : ℝ))) := by
      rw [sum_Icc_mul K hK (fun m => ∫ y : Fin d → ℝ, T_neg k m y) M_grid]
      rw [← sum_range_rev_M]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s < M_grid := Finset.mem_range.mp hs
      rw [dite_eq_left hs']
      let j : Fin M_grid := ⟨M_grid - 1 - s, sub_one_sub_lt s hs'⟩
      have hcongr_p :
          ∑ p ∈ Finset.Icc 1 K, ∫ y : Fin d → ℝ, T_neg k (s * K + p) y =
          ∑ p ∈ Finset.Icc 1 K, ∫ y : Fin d → ℝ,
            max (kernelFun P i (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) *
                  g (y + (segStart P i j.succ + (p : ℝ) * (P.ellVal i j / (K : ℝ))) • (-w)) -
                kernelFun P i (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) *
                  g (y + (segStart P i j.succ + ((p - 1 : ℕ) : ℝ) * (P.ellVal i j / (K : ℝ))) • (-w)))
              0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpK : p ≤ K := (Finset.mem_Icc.mp hp).2
        have hsub : s * K + p - 1 = s * K + (p - 1) := by omega
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only [T_neg]
        rw [hsub, hΦ_neg, hΦ_neg, matchedGrid_block P i hK hs' hpK,
          matchedGrid_block P i hK hs' (by omega)]
      rw [hcongr_p]
      exact block_integral_eq P i j (-w) g hK
    rw [h_split_y, hpos_blocks, hneg_blocks, ← Finset.sum_add_distrib]
  have hrhs_lim :
      Filter.Tendsto (fun k : ℕ =>
        ∑ j : Fin M_grid,
          ((if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) w g (P.ellVal i j / ((k + 1 : ℕ) : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / ((k + 1 : ℕ) : ℝ)))) +
           (if P.ellVal i j = 0 then 0
            else P.cVal i j *
              (forwardDiff (rGrid j) (-w) g (P.ellVal i j / ((k + 1 : ℕ) : ℝ)) /
                expQuot (rGrid j) (P.ellVal i j / ((k + 1 : ℕ) : ℝ))))))
        Filter.atTop
        (nhds (∑ j : Fin M_grid, P.cVal i j * symmVar (rGrid j) w g)) := by
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    have heq_symm : P.cVal i j * oneSidedVar (rGrid j) w g +
        P.cVal i j * oneSidedVar (rGrid j) (-w) g = P.cVal i j * symmVar (rGrid j) w g := by
      unfold symmVar
      ring
    rw [← heq_symm]
    exact (block_tendsto P i j w hg_adm).add (block_tendsto P i j (-w) hg_adm)
  have heq_lim := tendsto_nhds_unique (hmass_lim.congr hmass_eq) hrhs_lim
  change mass q = mass g + ∑ j : Fin M_grid, P.cVal i j * symmVar (rGrid j) w g
  linarith

lemma mass_matchedDilateOn_eq_neg_deriv {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) (u : ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    mass (matchedDilateOn P i w u f) = -erosionDerivRhs P w i f u := by
  rw [mass_matchedDilateOn_eq P i w u hf]
  unfold erosionDerivRhs
  ring

private lemma sum_range_sub_eq (g : ℕ → ℝ) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, (g k - g (k + 1)) = g 0 - g n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_range_sub_eq g n]
      ring

lemma integral_matchedDilate_interval {d : ℕ} (P : ProfileData) (i : Fin N_grid)
    (w : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    ∫ u in (uGrid i.castSucc)..(uGrid i.succ), mass (matchedDilate P w u f) =
      erosionMass P w f (uGrid i.castSucc) - erosionMass P w f (uGrid i.succ) := by
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  have heq_on : Set.EqOn (fun u => mass (matchedDilate P w u f))
      (fun u => -erosionDerivRhs P w i f u) (Set.uIoo (uGrid i.castSucc) (uGrid i.succ)) := by
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    dsimp only
    rw [matchedDilate_eq_on_Ico P i w ⟨hu.1.le, hu.2⟩ f, mass_matchedDilateOn_eq_neg_deriv P i w u hf]
  rw [intervalIntegral.integral_congr_uIoo heq_on, intervalIntegral.integral_neg,
    ← erosionMass_sub_eq_integral P w i hf]
  ring

theorem exact_mass_preservation {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    (∫ u in (0 : ℝ)..8, mass (matchedDilate P w u f)) + erosionMass P w f 8 = mass f := by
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
      simp [min_eq_left hk.le]
    · congr 1
      rw [Fin.ext_iff, Fin.val_succ]
      simp [min_eq_left (Nat.succ_le_of_lt hk)]
  have hint : ∀ k < N_grid,
      IntervalIntegrable (fun u => mass (matchedDilate P w u f)) volume (a k) (a (k + 1)) := by
    intro k hk
    let i : Fin N_grid := ⟨k, hk⟩
    rcases ha_step k hk with ⟨hk0, hk1⟩
    rw [hk0, hk1]
    have hle : uGrid i.castSucc ≤ uGrid i.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
    have hint_on : IntervalIntegrable (fun u => mass (matchedDilateOn P i w u f))
        volume (uGrid i.castSucc) (uGrid i.succ) :=
      (mass_matchedDilateOn_continuous P i w hf).intervalIntegrable _ _
    refine hint_on.congr_uIoo ?_
    intro u hu
    rw [Set.uIoo_of_le hle] at hu
    dsimp only
    exact congrArg mass (matchedDilate_eq_on_Ico P i w ⟨hu.1.le, hu.2⟩ f).symm
  have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haN] at hsum_adj
  have hsum_tel :
      ∑ k ∈ Finset.range N_grid, ∫ u in (a k)..(a (k + 1)), mass (matchedDilate P w u f) =
        erosionMass P w f (a 0) - erosionMass P w f (a N_grid) := by
    have hcongr :
        ∑ k ∈ Finset.range N_grid, ∫ u in (a k)..(a (k + 1)), mass (matchedDilate P w u f) =
          ∑ k ∈ Finset.range N_grid, (erosionMass P w f (a k) - erosionMass P w f (a (k + 1))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N_grid := Finset.mem_range.mp hk
      rcases ha_step k hk' with ⟨hk0, hk1⟩
      rw [hk0, hk1]
      exact integral_matchedDilate_interval P ⟨k, hk'⟩ w hf
    rw [hcongr]
    exact sum_range_sub_eq (fun k => erosionMass P w f (a k)) N_grid
  have hzero : erosionMass P w f 0 = mass f := by
    unfold erosionMass
    rw [weightedErode_zero_time P w hf]
  rw [← hsum_adj, hsum_tel, ha0, haN, hzero]
  ring

private lemma weightedErode_pos_support_contain {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) {x : Fin d → ℝ}
    (hx : 0 < weightedErode P w u f x) :
    ∀ t : ℝ, |t| ≤ P.TFun u → x + t • w ∈ suppBody f := by
  intro t ht
  let vec : Fin M_grid → ℝ := fun j =>
    if P.TFun u = 0 then 0 else (P.aFun j u / P.TFun u) * t
  have hvec_mem : vec ∈ erodeBox P u := by
    intro j
    dsimp only [vec]
    by_cases hT : P.TFun u = 0
    · rw [ite_eq_left hT, abs_zero]
      exact aFun_nonneg P j u
    · rw [ite_eq_right hT]
      have hT_pos : 0 < P.TFun u := lt_of_le_of_ne (TFun_nonneg P u) (Ne.symm hT)
      have ha_nn : 0 ≤ P.aFun j u := aFun_nonneg P j u
      have ha_le_T : P.aFun j u ≤ P.TFun u := by
        change P.aFun j u ≤ ∑ m : Fin M_grid, P.aFun m u
        exact Finset.single_le_sum (fun m _ => aFun_nonneg P m u) (Finset.mem_univ j)
      rw [abs_mul, abs_div, abs_of_nonneg ha_nn, abs_of_pos hT_pos]
      calc
        (P.aFun j u / P.TFun u) * |t|
          ≤ (P.aFun j u / P.TFun u) * P.TFun u :=
              mul_le_mul_of_nonneg_left ht (div_nonneg ha_nn hT_pos.le)
        _ = P.aFun j u := div_mul_cancel₀ _ hT_pos.ne'
  have hvec_sum : ∑ j : Fin M_grid, vec j = t := by
    dsimp only [vec]
    by_cases hT : P.TFun u = 0
    · simp only [ite_eq_left hT, Finset.sum_const_zero]
      rw [hT, abs_nonpos_iff] at ht
      exact ht.symm
    · simp only [ite_eq_right hT]
      rw [← Finset.sum_mul, ← Finset.sum_div]
      change (P.TFun u / P.TFun u) * t = t
      rw [div_self hT, one_mul]
  have hle := weightedErode_le_box_term P w u hf.continuous (admissible_nonneg hf) x hvec_mem
  rw [hvec_sum] at hle
  have hf_pos : 0 < f (x + t • w) := by
    by_contra hle0
    have hf0 : f (x + t • w) = 0 :=
      le_antisymm (not_lt.mp hle0) (admissible_nonneg hf (x + t • w))
    rw [hf0, mul_zero] at hle
    linarith
  exact subset_tsupport f hf_pos.ne'

set_option linter.unusedVariables false in
lemma matchedDilateOn_support_contain {d : ℕ} (P : ProfileData) (i : Fin N_grid) (w : Fin d → ℝ)
    {u : ℝ} (hu : 0 ≤ u) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    ∀ y ∈ suppBody (matchedDilateOn P i w u f),
      ∃ s : ℝ, |s| ≤ P.LVal i ∧ ∀ t : ℝ, |t| ≤ P.TFun u → y + s • w + t • w ∈ suppBody f := by
  intro y hy
  have hq_adm := admissible_matchedDilateOn P i w u hf
  rw [suppBody_eq_closure_pos hq_adm, mem_closure_iff_seq_limit] at hy
  obtain ⟨z, hz_mem, hz_lim⟩ := hy
  have hz_s : ∀ n : ℕ, ∃ s : ℝ, s ∈ Set.Icc (-P.LVal i) (P.LVal i) ∧
      0 < weightedErode P w u f (z n + s • w) := by
    intro n
    have hz_pos : 0 < matchedDilateOn P i w u f (z n) := hz_mem n
    obtain ⟨s, hs, hqs⟩ := matchedDilateOn_exists_mem P i w u hf (z n)
    refine ⟨s, hs, ?_⟩
    rw [hqs] at hz_pos
    exact pos_of_mul_pos_right hz_pos (kernelFun_pos P i s).le
  choose s hs_mem hs_pos using hz_s
  obtain ⟨s₀, hs₀_mem, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hs_mem
  refine ⟨s₀, abs_le.mpr hs₀_mem, fun t ht => ?_⟩
  have hseq_mem : ∀ n : ℕ, z (φ n) + s (φ n) • w + t • w ∈ suppBody f := fun n =>
    weightedErode_pos_support_contain P w u hf (hs_pos (φ n)) t ht
  have hseq_lim : Filter.Tendsto (fun n => z (φ n) + s (φ n) • w + t • w)
      Filter.atTop (nhds (y + s₀ • w + t • w)) :=
    ((hz_lim.comp hφ_mono.tendsto_atTop).add (hφ_lim.smul tendsto_const_nhds)).add
      tendsto_const_nhds
  exact (isClosed_tsupport f).mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)

lemma endpoint_support_contain {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    ∀ y ∈ suppBody (weightedErode P w 8 f),
      ∃ s : ℝ, |s| ≤ 0 ∧ ∀ t : ℝ, |t| ≤ P.TFun 8 → y + s • w + t • w ∈ suppBody f := by
  intro y hy
  refine ⟨0, by simp, fun t ht => ?_⟩
  rw [zero_smul, add_zero]
  have hg_adm := admissible_weightedErode P w 8 hf
  rw [suppBody_eq_closure_pos hg_adm, mem_closure_iff_seq_limit] at hy
  obtain ⟨z, hz_mem, hz_lim⟩ := hy
  have hseq_mem : ∀ n : ℕ, z n + t • w ∈ suppBody f := fun n =>
    weightedErode_pos_support_contain P w 8 hf (hz_mem n) t ht
  have hseq_lim : Filter.Tendsto (fun n => z n + t • w) Filter.atTop (nhds (y + t • w)) :=
    hz_lim.add tendsto_const_nhds
  exact (isClosed_tsupport f).mem_of_tendsto hseq_lim (Filter.Eventually.of_forall hseq_mem)

end KomlosConjecture.Profile.MatchedDilation

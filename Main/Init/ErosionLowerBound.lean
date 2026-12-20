import Main.Analysis.LogConcave
import Main.Grid.CertificateGrid
import Main.Init.PsiFunction
import Main.Analysis.Admissible
import Main.Grid.ProfileTable
import Main.Init.GaussianMixtureND
import Main.Analysis.Operators
import Main.Analysis.Variation
import Main.Init.CosineND
import Main.Profile.WeightedErosion
import Main.Init.CosineVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Init.ErosionLowerBound

open MeasureTheory
open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Init.PsiFunction
open KomlosConjecture.Analysis.Admissible
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Init.GaussianMixtureND
open KomlosConjecture.Analysis.Operators
open KomlosConjecture.Analysis.Variation
open KomlosConjecture.Init.CosineND
open KomlosConjecture.Profile.WeightedErosion
open KomlosConjecture.Init.CosineVariation

noncomputable def greedyDisp (P : ProfileData) (u : ℝ) (j : Fin (M_grid + 1)) : ℝ :=
  ∑ m : Fin M_grid, if (j : ℕ) ≤ (m : ℕ) then P.aFun m u else 0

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

private lemma integrable_sum_univ {d : ℕ} {ι : Type*} [Fintype ι]
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ j, Integrable (g j)) :
    Integrable (fun y => ∑ j : ι, g j y) := by
  have h : ∀ s : Finset ι, Integrable (fun y => ∑ j ∈ s, g j y) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using admissible_integrable (admissible_zero d)
    | @insert a s ha ih =>
        have heq : (fun y => ∑ j ∈ insert a s, g j y) = fun y => g a y + ∑ j ∈ s, g j y := by
          ext y
          exact Finset.sum_insert ha
        rw [heq]
        exact (hg a).add ih
  exact h Finset.univ

private lemma integral_sum_univ {d : ℕ} {ι : Type*} [Fintype ι]
    {g : ι → (Fin d → ℝ) → ℝ} (hg : ∀ j, Integrable (g j)) :
    (∫ y : Fin d → ℝ, ∑ j : ι, g j y) = ∑ j : ι, ∫ y : Fin d → ℝ, g j y := by
  have h : ∀ s : Finset ι,
      (∫ y : Fin d → ℝ, ∑ j ∈ s, g j y) = ∑ j ∈ s, ∫ y : Fin d → ℝ, g j y := by
    intro s
    classical
    have h_int : ∀ s' : Finset ι, Integrable (fun y : Fin d → ℝ => ∑ j ∈ s', g j y) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty =>
          simpa only [Finset.sum_empty] using admissible_integrable (admissible_zero d)
      | @insert b t hb iht =>
          have heq : (fun y => ∑ j ∈ insert b t, g j y) = fun y => g b y + ∑ j ∈ t, g j y := by
            ext y
            exact Finset.sum_insert hb
          rw [heq]
          exact (hg b).add iht
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, integral_zero]
    | @insert a s ha ih =>
        have heq : (fun y => ∑ j ∈ insert a s, g j y) = fun y => g a y + ∑ j ∈ s, g j y := by
          ext y
          exact Finset.sum_insert ha
        rw [heq, integral_add (hg a) (h_int s), ih, Finset.sum_insert ha]
  exact h Finset.univ

private lemma mul_max_zero_eq {c x : ℝ} (hc : 0 ≤ c) : c * max x 0 = max (c * x) 0 := by
  rcases le_total x 0 with hx | hx
  · have hcx : c * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hx
    rw [max_eq_right hx, mul_zero, max_eq_right hcx]
  · have hcx : 0 ≤ c * x := mul_nonneg hc hx
    rw [max_eq_left hx, max_eq_left hcx]

lemma greedyDisp_last (P : ProfileData) (u : ℝ) : greedyDisp P u ⟨M_grid, by decide⟩ = 0 := by
  unfold greedyDisp
  refine Finset.sum_eq_zero fun m _ => ?_
  exact ite_eq_right (Nat.not_le_of_gt m.isLt)

lemma greedyDisp_zero (P : ProfileData) (u : ℝ) : greedyDisp P u 0 = P.TFun u := by
  unfold greedyDisp ProfileData.TFun
  refine Finset.sum_congr rfl fun m _ => ?_
  exact ite_eq_left (Nat.zero_le _)

lemma greedyDisp_castSucc (P : ProfileData) (u : ℝ) (j : Fin M_grid) :
    greedyDisp P u j.castSucc = greedyDisp P u j.succ + P.aFun j u := by
  unfold greedyDisp
  have hsingle : P.aFun j u = ∑ m : Fin M_grid, if m = j then P.aFun j u else 0 :=
    (Fintype.sum_ite_eq' j (fun _ => P.aFun j u)).symm
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hj_cast : (j.castSucc : ℕ) = (j : ℕ) := rfl
  have hj_succ : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
  rw [hj_cast, hj_succ]
  by_cases hm : m = j
  · subst hm
    rw [ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self (m : ℕ)), ite_eq_left rfl, zero_add]
  · have hm_ne : (m : ℕ) ≠ (j : ℕ) := fun h => hm (Fin.ext h)
    by_cases hle : (j : ℕ) ≤ (m : ℕ)
    · rw [ite_eq_left hle, ite_eq_left (by omega), ite_eq_right hm, add_zero]
    · rw [ite_eq_right hle, ite_eq_right (by omega), ite_eq_right hm, add_zero]

lemma greedyDisp_antitone (P : ProfileData) (u : ℝ) : Antitone (greedyDisp P u) := by
  intro j₁ j₂ hj
  unfold greedyDisp
  refine Finset.sum_le_sum fun m _ => ?_
  have hj_nat : (j₁ : ℕ) ≤ (j₂ : ℕ) := Fin.le_def.mp hj
  by_cases h2 : (j₂ : ℕ) ≤ (m : ℕ)
  · rw [ite_eq_left h2, ite_eq_left (le_trans hj_nat h2)]
  · rw [ite_eq_right h2]
    split_ifs
    · exact aFun_nonneg P m u
    · exact le_rfl

lemma greedyDisp_segment_exists (P : ProfileData) (u : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hsT : s ≤ P.TFun u) :
    ∃ k : Fin M_grid, s ∈ Set.Icc (greedyDisp P u k.succ) (greedyDisp P u k.castSucc) := by
  have h_ind : ∀ n : ℕ, ∀ hn : n < M_grid + 1, greedyDisp P u ⟨n, hn⟩ ≤ s →
      ∃ k : Fin M_grid, s ∈ Set.Icc (greedyDisp P u k.succ) (greedyDisp P u k.castSucc) := by
    intro n
    induction n with
    | zero =>
        intro hn hle
        have h0_eq : (⟨0, hn⟩ : Fin (M_grid + 1)) = 0 := Fin.ext rfl
        rw [h0_eq, greedyDisp_zero] at hle
        have hs_eq : s = P.TFun u := le_antisymm hsT hle
        let k0 : Fin M_grid := ⟨0, by decide⟩
        have hk0_cast : k0.castSucc = 0 := Fin.ext rfl
        refine ⟨k0, ?_, ?_⟩
        · calc
            greedyDisp P u k0.succ ≤ greedyDisp P u k0.castSucc :=
              greedyDisp_antitone P u (Fin.castSucc_le_succ k0)
            _ = P.TFun u := by rw [hk0_cast, greedyDisp_zero]
            _ = s := hs_eq.symm
        · rw [hk0_cast, greedyDisp_zero, hs_eq]
    | succ n ih =>
        intro hn hle
        let k : Fin M_grid := ⟨n, Nat.lt_of_succ_lt_succ hn⟩
        have hk_succ : k.succ = ⟨n + 1, hn⟩ := Fin.ext rfl
        have hk_cast : k.castSucc = ⟨n, Nat.lt_of_succ_lt hn⟩ := Fin.ext rfl
        rcases le_total s (greedyDisp P u k.castSucc) with h_upper | h_lower
        · refine ⟨k, ?_, h_upper⟩
          rwa [hk_succ]
        · rw [hk_cast] at h_lower
          exact ih (Nat.lt_of_succ_lt hn) h_lower
  refine h_ind M_grid (by decide) ?_
  rw [greedyDisp_last]
  exact hs0

private lemma sum_ite_sub_succ (f : Fin (M_grid + 1) → ℝ) (m : Fin (M_grid + 1)) :
    (∑ j : Fin M_grid, if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) =
      f m - f ⟨M_grid, by decide⟩ := by
  let φ : Fin (M_grid + 1) → ℝ := fun i => if (m : ℕ) ≤ (i : ℕ) then f i else 0
  have h1 := Fin.sum_univ_castSucc φ
  have h2 := Fin.sum_univ_succ φ
  have h_diff : ∑ j : Fin M_grid, (φ j.castSucc - φ j.succ) = φ 0 - φ (Fin.last M_grid) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hlast_idx : Fin.last M_grid = ⟨M_grid, by decide⟩ := by
    rw [Fin.ext_iff, Fin.val_last]
  have hm_le : (m : ℕ) ≤ ((Fin.last M_grid : Fin (M_grid + 1)) : ℕ) := by
    rw [Fin.val_last]
    exact Nat.le_of_lt_succ m.isLt
  have hφ_last : φ (Fin.last M_grid) = f ⟨M_grid, by decide⟩ := by
    dsimp only [φ]
    rw [ite_eq_left hm_le, hlast_idx]
  by_cases hm0 : m = 0
  · subst hm0
    have h0_val : ((0 : Fin (M_grid + 1)) : ℕ) = 0 := rfl
    have hφ0 : φ 0 = f 0 := by
      dsimp only [φ]
      rw [h0_val, ite_eq_left (Nat.zero_le _)]
    have h_eq :
        (∑ j : Fin M_grid,
          if ((0 : Fin (M_grid + 1)) : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) =
          ∑ j : Fin M_grid, (φ j.castSucc - φ j.succ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [φ]
      rw [h0_val, ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
        ite_eq_left (Nat.zero_le _)]
    rw [h_eq, h_diff, hφ0, hφ_last]
  · have hm_pos : 0 < (m : ℕ) := Nat.pos_of_ne_zero (fun h => hm0 (Fin.ext h))
    have hm_le_M : (m : ℕ) ≤ M_grid := Nat.le_of_lt_succ m.isLt
    let k : Fin M_grid := ⟨(m : ℕ) - 1, by omega⟩
    have hk_val : (k : ℕ) = (m : ℕ) - 1 := rfl
    have hk_succ : k.succ = m := Fin.ext (show (k : ℕ) + 1 = (m : ℕ) by omega)
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]
      exact ite_eq_right (by rw [Fin.val_zero]; omega)
    have h_term : ∀ j : Fin M_grid,
        φ j.castSucc - φ j.succ =
          (if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) -
            (if j = k then f m else 0) := by
      intro j
      dsimp only [φ]
      have hj_cast : (j.castSucc : ℕ) = (j : ℕ) := rfl
      have hj_succ : (j.succ : ℕ) = (j : ℕ) + 1 := rfl
      rw [hj_cast, hj_succ]
      by_cases hmj : (m : ℕ) ≤ (j : ℕ)
      · have hjk : j ≠ k := by
          intro h
          subst h
          omega
        rw [ite_eq_left hmj, ite_eq_left (by omega), ite_eq_left hmj, ite_eq_right hjk, sub_zero]
      · by_cases hjk : j = k
        · subst hjk
          have h_eq : (m : ℕ) ≤ (k : ℕ) + 1 := by omega
          rw [ite_eq_right hmj, ite_eq_left h_eq, ite_eq_right hmj, ite_eq_left rfl, hk_succ,
            zero_sub]
        · have hk_ne : (j : ℕ) ≠ (k : ℕ) := fun h => hjk (Fin.ext h)
          have hnot : ¬ ((m : ℕ) ≤ (j : ℕ) + 1) := by omega
          rw [ite_eq_right hmj, ite_eq_right hnot, ite_eq_right hmj, ite_eq_right hjk, sub_self]
    have hsum :
        ∑ j : Fin M_grid, (φ j.castSucc - φ j.succ) =
          (∑ j : Fin M_grid, if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) - f m := by
      calc
        ∑ j : Fin M_grid, (φ j.castSucc - φ j.succ)
          = ∑ j : Fin M_grid,
              ((if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) -
                (if j = k then f m else 0)) := Finset.sum_congr rfl (fun j _ => h_term j)
        _ = (∑ j : Fin M_grid, if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) -
              ∑ j : Fin M_grid, if j = k then f m else 0 := by rw [Finset.sum_sub_distrib]
        _ = (∑ j : Fin M_grid, if (m : ℕ) ≤ (j : ℕ) then f j.castSucc - f j.succ else 0) - f m := by
              rw [Fintype.sum_ite_eq' k (fun _ => f m)]
    linarith [h_diff, hφ0, hφ_last, hsum]

lemma box_cost_dual_bound (P : ProfileData) (u : ℝ) {s_vec : Fin M_grid → ℝ}
    (hs : s_vec ∈ erodeBox P u) (k : Fin M_grid) :
    P.HFun k.succ u + rGrid k * (|∑ j : Fin M_grid, s_vec j| - greedyDisp P u k.succ) ≤
      ∑ j : Fin M_grid, rGrid j * |s_vec j| := by
  have h_abs : |∑ j : Fin M_grid, s_vec j| ≤ ∑ j : Fin M_grid, |s_vec j| :=
    abs_sum_univ_le s_vec
  have h_r_abs : rGrid k * |∑ j : Fin M_grid, s_vec j| ≤ ∑ j : Fin M_grid, rGrid k * |s_vec j| := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h_abs (rGrid_pos k).le
  have h_term : ∀ j : Fin M_grid,
      (if (k.succ : ℕ) ≤ (j : ℕ) then (rGrid j - rGrid k) * P.aFun j u else 0) ≤
        (rGrid j - rGrid k) * |s_vec j| := by
    intro j
    have hk_succ : (k.succ : ℕ) = (k : ℕ) + 1 := rfl
    by_cases hkj : (k.succ : ℕ) ≤ (j : ℕ)
    · rw [ite_eq_left hkj]
      have hlt : k < j := Fin.lt_def.mpr (by rw [hk_succ] at hkj; omega)
      have hr_le : rGrid j - rGrid k ≤ 0 := sub_nonpos.mpr (rGrid_strictAnti hlt).le
      have hsj : |s_vec j| ≤ P.aFun j u := hs j
      nlinarith
    · rw [ite_eq_right hkj]
      have hjk : j ≤ k := Fin.le_def.mpr (by rw [hk_succ] at hkj; omega)
      have hr_nn : 0 ≤ rGrid j - rGrid k := sub_nonneg.mpr (rGrid_strictAnti.antitone hjk)
      exact mul_nonneg hr_nn (abs_nonneg (s_vec j))
  have h_sum_terms :
      (∑ j : Fin M_grid, if (k.succ : ℕ) ≤ (j : ℕ) then (rGrid j - rGrid k) * P.aFun j u else 0) ≤
        ∑ j : Fin M_grid, (rGrid j - rGrid k) * |s_vec j| :=
    Finset.sum_le_sum fun j _ => h_term j
  have h_lhs_eq :
      (∑ j : Fin M_grid, if (k.succ : ℕ) ≤ (j : ℕ) then (rGrid j - rGrid k) * P.aFun j u else 0) =
        P.HFun k.succ u - rGrid k * greedyDisp P u k.succ := by
    have hsplit : ∀ j : Fin M_grid,
        (if (k.succ : ℕ) ≤ (j : ℕ) then (rGrid j - rGrid k) * P.aFun j u else 0) =
          (if (k.succ : ℕ) ≤ (j : ℕ) then P.HFun j.castSucc u - P.HFun j.succ u else 0) -
            rGrid k * (if (k.succ : ℕ) ≤ (j : ℕ) then P.aFun j u else 0) := by
      intro j
      by_cases hkj : (k.succ : ℕ) ≤ (j : ℕ)
      · rw [ite_eq_left hkj, ite_eq_left hkj, ite_eq_left hkj, sub_mul, rGrid_mul_aFun P j u]
      · rw [ite_eq_right hkj, ite_eq_right hkj, ite_eq_right hkj, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_ite_sub_succ (fun j => P.HFun j u) k.succ, HFun_last P u, sub_zero]
    rfl
  have h_rhs_eq :
      (∑ j : Fin M_grid, (rGrid j - rGrid k) * |s_vec j|) =
        (∑ j : Fin M_grid, rGrid j * |s_vec j|) - ∑ j : Fin M_grid, rGrid k * |s_vec j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_lhs_eq, h_rhs_eq] at h_sum_terms
  rw [mul_sub]
  linarith

private lemma b_last_sub_le_sum_max (b : Fin (M_grid + 1) → ℝ) (m : Fin (M_grid + 1)) :
    b ⟨M_grid, by decide⟩ - b m ≤ ∑ j : Fin M_grid, max (b j.succ - b j.castSucc) 0 := by
  have htel :
      b ⟨M_grid, by decide⟩ - b m =
        ∑ j : Fin M_grid, if (m : ℕ) ≤ (j : ℕ) then b j.succ - b j.castSucc else 0 := by
    have h := sum_ite_sub_succ (fun j => -b j) m
    have hneg : ∀ j : Fin M_grid,
        (if (m : ℕ) ≤ (j : ℕ) then -b j.castSucc - -b j.succ else 0) =
          if (m : ℕ) ≤ (j : ℕ) then b j.succ - b j.castSucc else 0 := by
      intro j
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => hneg j)] at h
    linarith
  rw [htel]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma prodCosine_weightedErode_pointwise_lb {d : ℕ} (P : ProfileData) (w : Fin d → ℝ)
    (u : ℝ) (y : Fin d → ℝ) :
    let bPlus : Fin (M_grid + 1) → ℝ := fun j => Real.exp (P.HFun j u) * prodCosine (y + greedyDisp P u j • w)
    let bMinus : Fin (M_grid + 1) → ℝ := fun j => Real.exp (P.HFun j u) * prodCosine (y - greedyDisp P u j • w)
    prodCosine y - Real.exp u * weightedErode P w u prodCosine y ≤
      ∑ j : Fin M_grid, max (bPlus j.succ - bPlus j.castSucc) 0 +
      ∑ j : Fin M_grid, max (bMinus j.succ - bMinus j.castSucc) 0 := by
  dsimp only
  let bPlus : Fin (M_grid + 1) → ℝ :=
    fun j => Real.exp (P.HFun j u) * prodCosine (y + greedyDisp P u j • w)
  let bMinus : Fin (M_grid + 1) → ℝ :=
    fun j => Real.exp (P.HFun j u) * prodCosine (y - greedyDisp P u j • w)
  change prodCosine y - Real.exp u * weightedErode P w u prodCosine y ≤
    ∑ j : Fin M_grid, max (bPlus j.succ - bPlus j.castSucc) 0 +
    ∑ j : Fin M_grid, max (bMinus j.succ - bMinus j.castSucc) 0
  obtain ⟨s_vec, hs_box, hs_att⟩ :=
    weightedErode_exists_box_mem P w u prodCosine_continuous prodCosine_nonneg y
  set s : ℝ := ∑ j : Fin M_grid, s_vec j
  have h_att_mul :
      Real.exp u * weightedErode P w u prodCosine y =
        Real.exp (∑ j : Fin M_grid, rGrid j * |s_vec j|) * prodCosine (y + s • w) := by
    rw [hs_att, ← mul_assoc, ← mul_assoc, ← Real.exp_add, show u + -u = 0 by ring,
      Real.exp_zero, one_mul]
  have hs_le_T : |s| ≤ P.TFun u := by
    calc
      |s| ≤ ∑ j : Fin M_grid, |s_vec j| := abs_sum_univ_le s_vec
      _ ≤ ∑ j : Fin M_grid, P.aFun j u := Finset.sum_le_sum fun j _ => hs_box j
      _ = P.TFun u := rfl
  obtain ⟨k, hk⟩ := greedyDisp_segment_exists P u (abs_nonneg s) hs_le_T
  set A : ℝ := greedyDisp P u k.succ
  set B : ℝ := greedyDisp P u k.castSucc
  have h_exp_lb :
      Real.exp (P.HFun k.succ u + rGrid k * (|s| - A)) * prodCosine (y + s • w) ≤
        Real.exp u * weightedErode P w u prodCosine y := by
    rw [h_att_mul]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (box_cost_dual_bound P u hs_box k))
      (prodCosine_nonneg (y + s • w))
  have h_H_cast : P.HFun k.succ u + rGrid k * (B - A) = P.HFun k.castSucc u := by
    have hBA : B - A = P.aFun k u := by
      dsimp only [A, B]
      linarith [greedyDisp_castSucc P u k]
    rw [hBA, rGrid_mul_aFun P k u]
    ring
  let t : ℝ := if A = B then 0 else (|s| - A) / (B - A)
  have ht0 : 0 ≤ t := by
    dsimp only [t]
    split_ifs with hAB
    · exact le_rfl
    · have hlt : A < B := lt_of_le_of_ne (le_trans hk.1 hk.2) hAB
      exact div_nonneg (sub_nonneg.mpr hk.1) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    split_ifs with hAB
    · exact zero_le_one
    · have hlt : A < B := lt_of_le_of_ne (le_trans hk.1 hk.2) hAB
      exact (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hk.2 A)
  have ht_comb : (1 - t) • A + t • B = |s| := by
    rw [smul_eq_mul, smul_eq_mul]
    dsimp only [t]
    split_ifs with hAB
    · have hsA : |s| = A := le_antisymm (by rw [hAB]; exact hk.2) hk.1
      rw [hsA]
      ring
    · have hBA : B - A ≠ 0 := sub_ne_zero.mpr (Ne.symm hAB)
      calc
        (1 - (|s| - A) / (B - A)) * A + ((|s| - A) / (B - A)) * B
          = A + ((|s| - A) / (B - A)) * (B - A) := by ring
        _ = A + (|s| - A) := by rw [div_mul_cancel₀ _ hBA]
        _ = |s| := by ring
  have h_ray_bound : ∀ v : Fin d → ℝ, s • w = |s| • v →
      prodCosine y - Real.exp u * weightedErode P w u prodCosine y ≤
        ∑ j : Fin M_grid,
          max (Real.exp (P.HFun j.succ u) * prodCosine (y + greedyDisp P u j.succ • v) -
            Real.exp (P.HFun j.castSucc u) * prodCosine (y + greedyDisp P u j.castSucc • v)) 0 := by
    intro v hsv
    let b : Fin (M_grid + 1) → ℝ :=
      fun j => Real.exp (P.HFun j u) * prodCosine (y + greedyDisp P u j • v)
    let g : ℝ → ℝ :=
      fun r' => Real.exp (rGrid k * r' + (P.HFun k.succ u - rGrid k * A)) * prodCosine (y + r' • v)
    have hg_lc : LogConcave g :=
      logConcave_mul (logConcave_exp_affine _ _) (logConcave_comp_ray y v prodCosine_logConcave)
    have hg_on : LogConcaveOn Set.univ g := logConcave_iff_univ.mp hg_lc
    have hg_quasi := logConcaveOn_quasiconcave hg_on (Set.mem_univ A) (Set.mem_univ B) ht0 ht1
    rw [ht_comb] at hg_quasi
    have hg_s : g |s| = Real.exp (P.HFun k.succ u + rGrid k * (|s| - A)) * prodCosine (y + s • w) := by
      dsimp only [g]
      rw [← hsv, show rGrid k * |s| + (P.HFun k.succ u - rGrid k * A) =
        P.HFun k.succ u + rGrid k * (|s| - A) by ring]
    have hg_A : g A = b k.succ := by
      dsimp only [g, b, A]
      rw [show rGrid k * greedyDisp P u k.succ + (P.HFun k.succ u - rGrid k * greedyDisp P u k.succ) =
        P.HFun k.succ u by ring]
    have hg_B : g B = b k.castSucc := by
      dsimp only [g, b, B]
      have h_exp : rGrid k * greedyDisp P u k.castSucc +
          (P.HFun k.succ u - rGrid k * greedyDisp P u k.succ) = P.HFun k.castSucc u := by
        linarith [h_H_cast]
      rw [h_exp]
    rw [hg_s, hg_A, hg_B] at hg_quasi
    have hb_last : b ⟨M_grid, by decide⟩ = prodCosine y := by
      dsimp only [b]
      rw [HFun_last P u, greedyDisp_last P u, Real.exp_zero, one_mul, zero_smul, add_zero]
    have h_exists_m : ∃ m : Fin (M_grid + 1),
        b m ≤ Real.exp u * weightedErode P w u prodCosine y := by
      rcases le_total (b k.succ) (b k.castSucc) with hmin | hmin
      · rw [min_eq_left hmin] at hg_quasi
        exact ⟨k.succ, le_trans hg_quasi h_exp_lb⟩
      · rw [min_eq_right hmin] at hg_quasi
        exact ⟨k.castSucc, le_trans hg_quasi h_exp_lb⟩
    obtain ⟨m, hm⟩ := h_exists_m
    calc
      prodCosine y - Real.exp u * weightedErode P w u prodCosine y
        ≤ b ⟨M_grid, by decide⟩ - b m := by rw [hb_last]; linarith
      _ ≤ ∑ j : Fin M_grid, max (b j.succ - b j.castSucc) 0 := b_last_sub_le_sum_max b m
  have hSPlus_nn : 0 ≤ ∑ j : Fin M_grid, max (bPlus j.succ - bPlus j.castSucc) 0 :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  have hSMinus_nn : 0 ≤ ∑ j : Fin M_grid, max (bMinus j.succ - bMinus j.castSucc) 0 :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  rcases le_total 0 s with hs_nn | hs_np
  · have h_plus := h_ray_bound w (by rw [abs_of_nonneg hs_nn])
    have h_sum_plus :
        (∑ j : Fin M_grid,
          max (Real.exp (P.HFun j.succ u) * prodCosine (y + greedyDisp P u j.succ • w) -
            Real.exp (P.HFun j.castSucc u) * prodCosine (y + greedyDisp P u j.castSucc • w)) 0) =
          ∑ j : Fin M_grid, max (bPlus j.succ - bPlus j.castSucc) 0 := rfl
    rw [h_sum_plus] at h_plus
    linarith
  · have h_minus := h_ray_bound (-w) (by rw [abs_of_nonpos hs_np, neg_smul, smul_neg, neg_neg])
    have h_minus_pt : ∀ j : Fin (M_grid + 1),
        y + greedyDisp P u j • (-w) = y - greedyDisp P u j • w := fun j => by
      rw [smul_neg, ← sub_eq_add_neg]
    simp_rw [h_minus_pt] at h_minus
    have h_sum_minus :
        (∑ j : Fin M_grid,
          max (Real.exp (P.HFun j.succ u) * prodCosine (y - greedyDisp P u j.succ • w) -
            Real.exp (P.HFun j.castSucc u) * prodCosine (y - greedyDisp P u j.castSucc • w)) 0) =
          ∑ j : Fin M_grid, max (bMinus j.succ - bMinus j.castSucc) 0 := rfl
    rw [h_sum_minus] at h_minus
    linarith

private lemma integrable_max_shift_sub {d : ℕ} (c₁ c₂ : ℝ) (v₁ v₂ : Fin d → ℝ) :
    Integrable (fun y : Fin d → ℝ => max (c₁ * prodCosine (y + v₁) - c₂ * prodCosine (y + v₂)) 0) := by
  have hcont : Continuous (fun y : Fin d → ℝ =>
      max (c₁ * prodCosine (y + v₁) - c₂ * prodCosine (y + v₂)) 0) :=
    ((continuous_const.mul (prodCosine_continuous.comp (continuous_id.add continuous_const))).sub
      (continuous_const.mul (prodCosine_continuous.comp (continuous_id.add continuous_const)))).max
      continuous_const
  let K₀ : Set (Fin d → ℝ) := tsupport (prodCosine (d := d))
  have hK₀ : IsCompact K₀ := prodCosine_hasCompactSupport.isCompact
  let K : Set (Fin d → ℝ) :=
    ((fun z : Fin d → ℝ => z - v₁) '' K₀) ∪ ((fun z : Fin d → ℝ => z - v₂) '' K₀)
  have hK : IsCompact K :=
    (hK₀.image (continuous_id.sub continuous_const)).union
      (hK₀.image (continuous_id.sub continuous_const))
  have hsupp : HasCompactSupport (fun y : Fin d → ℝ =>
      max (c₁ * prodCosine (y + v₁) - c₂ * prodCosine (y + v₂)) 0) := by
    refine HasCompactSupport.intro hK fun y hy => ?_
    have hy1 : y + v₁ ∉ K₀ := by
      intro hmem
      apply hy
      exact Or.inl ⟨y + v₁, hmem, by ext i; simp⟩
    have hy2 : y + v₂ ∉ K₀ := by
      intro hmem
      apply hy
      exact Or.inr ⟨y + v₂, hmem, by ext i; simp⟩
    have h1 : prodCosine (y + v₁) = 0 :=
      Function.notMem_support.mp fun hsup => hy1 (subset_tsupport _ hsup)
    have h2 : prodCosine (y + v₂) = 0 :=
      Function.notMem_support.mp fun hsup => hy2 (subset_tsupport _ hsup)
    rw [h1, h2, mul_zero, mul_zero, sub_zero, max_self]
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma forwardDiff_le_expQuot_mul_oneSidedVar {d : ℕ} {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (v : Fin d → ℝ) {f : (Fin d → ℝ) → ℝ} (hf : Admissible f) :
    forwardDiff r v f a ≤ expQuot r a * oneSidedVar r v f := by
  have hd_adm : Admissible (dilatePlus r a v f) := admissible_dilatePlus ha v hf
  have hd_int : Integrable (dilatePlus r a v f) := admissible_integrable hd_adm
  have hf_int : Integrable f := admissible_integrable hf
  have h_pt : ∀ z : Fin d → ℝ,
      max (Real.exp (-r * a) * f (z + a • v) - f z) 0 ≤ dilatePlus r a v f z - f z := by
    intro z
    have h1 : f z ≤ dilatePlus r a v f z := self_le_dilatePlus ha v hf.continuous z
    have h2 : Real.exp (-r * a) * f (z + a • v) ≤ dilatePlus r a v f z := by
      let ψ : ℝ → ℝ := fun s => Real.exp (-r * s) * f (z + s • v)
      have hψ_cont : Continuous ψ :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (hf.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
      have hbdd : BddAbove (ψ '' Set.Icc 0 a) := (isCompact_Icc.image hψ_cont).bddAbove
      exact le_csSup hbdd ⟨a, ⟨ha, le_rfl⟩, rfl⟩
    exact max_le (by linarith) (by linarith)
  have hfd_cont : Continuous (fun z : Fin d → ℝ => max (Real.exp (-r * a) * f (z + a • v) - f z) 0) :=
    ((continuous_const.mul (hf.continuous.comp (continuous_id.add continuous_const))).sub
      hf.continuous).max continuous_const
  have hfd_int : Integrable (fun z : Fin d → ℝ => max (Real.exp (-r * a) * f (z + a • v) - f z) 0) := by
    refine (hd_int.sub hf_int).mono' hfd_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ max (Real.exp (-r * a) * f (z + a • v) - f z) 0 := le_max_right _ _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact h_pt z
  calc
    forwardDiff r v f a
      = ∫ z : Fin d → ℝ, max (Real.exp (-r * a) * f (z + a • v) - f z) 0 := rfl
    _ ≤ ∫ z : Fin d → ℝ, (dilatePlus r a v f z - f z) :=
        integral_mono hfd_int (hd_int.sub hf_int) h_pt
    _ = mass (dilatePlus r a v f) - mass f := integral_sub hd_int hf_int
    _ = expQuot r a * oneSidedVar r v f := by
        rw [mass_dilatePlus_eq hr ha v hf]
        ring

theorem erosionMass_prodCosine_ge {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ) :
    erosionMass P w (prodCosine (d := d)) u ≥
      Real.exp (-u) * (1 - ∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) * (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d)))) := by
  let TPlus : Fin M_grid → (Fin d → ℝ) → ℝ := fun j y =>
    max (Real.exp (P.HFun j.succ u) * prodCosine (y + greedyDisp P u j.succ • w) -
      Real.exp (P.HFun j.castSucc u) * prodCosine (y + greedyDisp P u j.castSucc • w)) 0
  let TMinus : Fin M_grid → (Fin d → ℝ) → ℝ := fun j y =>
    max (Real.exp (P.HFun j.succ u) * prodCosine (y - greedyDisp P u j.succ • w) -
      Real.exp (P.HFun j.castSucc u) * prodCosine (y - greedyDisp P u j.castSucc • w)) 0
  have hplus_int : ∀ j : Fin M_grid, Integrable (TPlus j) := fun j =>
    integrable_max_shift_sub _ _ _ _
  have hminus_int : ∀ j : Fin M_grid, Integrable (TMinus j) := fun j => by
    have heq : TMinus j = fun y : Fin d → ℝ =>
        max (Real.exp (P.HFun j.succ u) * prodCosine (y + -(greedyDisp P u j.succ • w)) -
          Real.exp (P.HFun j.castSucc u) * prodCosine (y + -(greedyDisp P u j.castSucc • w))) 0 := by
      ext y
      simp only [TMinus, sub_eq_add_neg]
    rw [heq]
    exact integrable_max_shift_sub _ _ _ _
  have h_int_plus : ∀ j : Fin M_grid,
      (∫ y : Fin d → ℝ, TPlus j y) =
        Real.exp (P.HFun j.castSucc u) * forwardDiff (rGrid j) (-w) (prodCosine (d := d)) (P.aFun j u) := by
    intro j
    let v : Fin d → ℝ := -(greedyDisp P u j.castSucc • w)
    rw [← integral_add_right_eq_self (TPlus j) v]
    have hpt : ∀ z : Fin d → ℝ,
        TPlus j (z + v) =
          Real.exp (P.HFun j.castSucc u) *
            max (Real.exp (-rGrid j * P.aFun j u) * prodCosine (z + P.aFun j u • (-w)) - prodCosine z) 0 := by
      intro z
      have harg1 : (z + v) + greedyDisp P u j.succ • w = z + P.aFun j u • (-w) := by
        ext i
        simp only [v, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        rw [greedyDisp_castSucc P u j]
        ring
      have harg2 : (z + v) + greedyDisp P u j.castSucc • w = z := by
        ext i
        simp only [v, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hexp : Real.exp (P.HFun j.succ u) =
          Real.exp (P.HFun j.castSucc u) * Real.exp (-rGrid j * P.aFun j u) := by
        rw [← Real.exp_add]
        congr 1
        linarith [rGrid_mul_aFun P j u]
      dsimp only [TPlus]
      rw [harg1, harg2, hexp, mul_assoc, ← mul_sub,
        ← mul_max_zero_eq (Real.exp_nonneg (P.HFun j.castSucc u))]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    rfl
  have h_int_minus : ∀ j : Fin M_grid,
      (∫ y : Fin d → ℝ, TMinus j y) =
        Real.exp (P.HFun j.castSucc u) * forwardDiff (rGrid j) w (prodCosine (d := d)) (P.aFun j u) := by
    intro j
    let v : Fin d → ℝ := greedyDisp P u j.castSucc • w
    rw [← integral_add_right_eq_self (TMinus j) v]
    have hpt : ∀ z : Fin d → ℝ,
        TMinus j (z + v) =
          Real.exp (P.HFun j.castSucc u) *
            max (Real.exp (-rGrid j * P.aFun j u) * prodCosine (z + P.aFun j u • w) - prodCosine z) 0 := by
      intro z
      have harg1 : (z + v) - greedyDisp P u j.succ • w = z + P.aFun j u • w := by
        ext i
        simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [greedyDisp_castSucc P u j]
        ring
      have harg2 : (z + v) - greedyDisp P u j.castSucc • w = z := by
        ext i
        simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hexp : Real.exp (P.HFun j.succ u) =
          Real.exp (P.HFun j.castSucc u) * Real.exp (-rGrid j * P.aFun j u) := by
        rw [← Real.exp_add]
        congr 1
        linarith [rGrid_mul_aFun P j u]
      dsimp only [TMinus]
      rw [harg1, harg2, hexp, mul_assoc, ← mul_sub,
        ← mul_max_zero_eq (Real.exp_nonneg (P.HFun j.castSucc u))]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    rfl
  have hexp_quot_eq : ∀ j : Fin M_grid,
      Real.exp (P.HFun j.castSucc u) * expQuot (rGrid j) (P.aFun j u) =
        (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) * xGrid j.succ := by
    intro j
    unfold expQuot
    have hmul : -rGrid j * P.aFun j u = P.HFun j.succ u - P.HFun j.castSucc u := by
      linarith [rGrid_mul_aFun P j u]
    rw [hmul, rGrid_eq j, one_div, div_inv_eq_mul, ← mul_assoc, mul_sub, mul_one,
      ← Real.exp_add, add_sub_cancel]
  have hj_bound : ∀ j : Fin M_grid,
      (∫ y : Fin d → ℝ, TPlus j y) + (∫ y : Fin d → ℝ, TMinus j y) ≤
        (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
          (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d))) := by
    intro j
    rw [h_int_plus j, h_int_minus j]
    have h1 := forwardDiff_le_expQuot_mul_oneSidedVar (rGrid_pos j) (aFun_nonneg P j u) (-w)
      prodCosine_admissible
    have h2 := forwardDiff_le_expQuot_mul_oneSidedVar (rGrid_pos j) (aFun_nonneg P j u) w
      prodCosine_admissible
    have hexp_nn : 0 ≤ Real.exp (P.HFun j.castSucc u) := Real.exp_nonneg _
    calc
      Real.exp (P.HFun j.castSucc u) * forwardDiff (rGrid j) (-w) prodCosine (P.aFun j u) +
          Real.exp (P.HFun j.castSucc u) * forwardDiff (rGrid j) w prodCosine (P.aFun j u)
        ≤ Real.exp (P.HFun j.castSucc u) *
              (expQuot (rGrid j) (P.aFun j u) * oneSidedVar (rGrid j) (-w) prodCosine) +
            Real.exp (P.HFun j.castSucc u) *
              (expQuot (rGrid j) (P.aFun j u) * oneSidedVar (rGrid j) w prodCosine) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hexp_nn) (mul_le_mul_of_nonneg_left h2 hexp_nn)
      _ = (Real.exp (P.HFun j.castSucc u) * expQuot (rGrid j) (P.aFun j u)) *
            (oneSidedVar (rGrid j) w prodCosine + oneSidedVar (rGrid j) (-w) prodCosine) := by ring
      _ = ((Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) * xGrid j.succ) *
            symmVar (rGrid j) w (prodCosine (d := d)) := by
            rw [hexp_quot_eq j]
            rfl
      _ = (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
            (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d))) := by ring
  have hcos_int : Integrable (prodCosine (d := d)) := admissible_integrable prodCosine_admissible
  have her_adm : Admissible (weightedErode P w u (prodCosine (d := d))) :=
    admissible_weightedErode P w u prodCosine_admissible
  have her_int : Integrable (fun y : Fin d → ℝ => Real.exp u * weightedErode P w u prodCosine y) :=
    (admissible_integrable her_adm).const_mul (Real.exp u)
  have hlhs_int : Integrable (fun y : Fin d → ℝ => prodCosine y - Real.exp u * weightedErode P w u prodCosine y) :=
    hcos_int.sub her_int
  have hsum_plus_int : Integrable (fun y : Fin d → ℝ => ∑ j : Fin M_grid, TPlus j y) :=
    integrable_sum_univ hplus_int
  have hsum_minus_int : Integrable (fun y : Fin d → ℝ => ∑ j : Fin M_grid, TMinus j y) :=
    integrable_sum_univ hminus_int
  have hrhs_int : Integrable (fun y : Fin d → ℝ => (∑ j : Fin M_grid, TPlus j y) + ∑ j : Fin M_grid, TMinus j y) :=
    hsum_plus_int.add hsum_minus_int
  have hlhs_eq :
      (∫ y : Fin d → ℝ, (prodCosine y - Real.exp u * weightedErode P w u prodCosine y)) =
        1 - Real.exp u * erosionMass P w (prodCosine (d := d)) u := by
    rw [integral_sub hcos_int her_int, integral_const_mul]
    change mass (prodCosine (d := d)) - Real.exp u * erosionMass P w (prodCosine (d := d)) u = _
    rw [prodCosine_mass_eq_one d]
  have hrhs_eq :
      (∫ y : Fin d → ℝ, ((∑ j : Fin M_grid, TPlus j y) + ∑ j : Fin M_grid, TMinus j y)) =
        ∑ j : Fin M_grid, ((∫ y : Fin d → ℝ, TPlus j y) + (∫ y : Fin d → ℝ, TMinus j y)) := by
    rw [integral_add hsum_plus_int hsum_minus_int,
      integral_sum_univ hplus_int, integral_sum_univ hminus_int,
      ← Finset.sum_add_distrib]
  have h_final :
      1 - Real.exp u * erosionMass P w (prodCosine (d := d)) u ≤
        ∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
          (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d))) := by
    calc
      1 - Real.exp u * erosionMass P w (prodCosine (d := d)) u
        = ∫ y : Fin d → ℝ, (prodCosine y - Real.exp u * weightedErode P w u prodCosine y) :=
            hlhs_eq.symm
      _ ≤ ∫ y : Fin d → ℝ, ((∑ j : Fin M_grid, TPlus j y) + ∑ j : Fin M_grid, TMinus j y) :=
            integral_mono hlhs_int hrhs_int (fun y => prodCosine_weightedErode_pointwise_lb P w u y)
      _ = ∑ j : Fin M_grid, ((∫ y : Fin d → ℝ, TPlus j y) + (∫ y : Fin d → ℝ, TMinus j y)) :=
            hrhs_eq
      _ ≤ ∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
            (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d))) :=
            Finset.sum_le_sum fun j _ => hj_bound j
  have h_mul :
      Real.exp (-u) * (1 - ∑ j : Fin M_grid,
        (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
          (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d)))) ≤
        Real.exp (-u) * (Real.exp u * erosionMass P w (prodCosine (d := d)) u) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg (-u))
  have h_cancel :
      Real.exp (-u) * (Real.exp u * erosionMass P w (prodCosine (d := d)) u) =
        erosionMass P w (prodCosine (d := d)) u := by
    rw [← mul_assoc, ← Real.exp_add, show -u + u = 0 by ring, Real.exp_zero, one_mul]
  exact h_mul.trans_eq h_cancel

theorem erosionMass_prodCosine_ge_chi2 {d : ℕ} (P : ProfileData) (w : Fin d → ℝ) (u : ℝ) :
    erosionMass P w (prodCosine (d := d)) u ≥
      Real.exp (-u) * (1 - ∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) * (∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v)) := by
  have h := erosionMass_prodCosine_ge P w u
  have heq :
      (∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
        (xGrid j.succ * symmVar (rGrid j) w (prodCosine (d := d)))) =
      ∑ j : Fin M_grid, (Real.exp (P.HFun j.castSucc u) - Real.exp (P.HFun j.succ u)) *
        (∫ v in posOrthant d, psi (xGrid j.succ) (scaleVar w v) * prodChi2_3Pdf v) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [xGrid_mul_symmVar_prodCosine]
  rwa [heq] at h

end KomlosConjecture.Init.ErosionLowerBound

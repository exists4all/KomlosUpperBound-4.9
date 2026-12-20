import Main.Grid.CertificateGrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Grid.ProfileTable

open KomlosConjecture.Grid.CertificateGrid

noncomputable def ellFromH (h : Fin N_grid → Fin M_grid → ℝ) (i : Fin N_grid) (j : Fin M_grid) : ℝ :=
  let hExt : Fin (M_grid + 1) → ℝ := Fin.snoc (h i) 0
  xGrid j.succ * Real.log ((1 - hExt j.succ) / (1 - hExt j.castSucc))

noncomputable def LValFromH (h : Fin N_grid → Fin M_grid → ℝ) (i : Fin N_grid) : ℝ :=
  ∑ j : Fin M_grid, ellFromH h i j

structure ProfileData where
  h : Fin N_grid → Fin M_grid → ℝ
  h_nonneg : ∀ i j, 0 ≤ h i j
  h_lt_one : ∀ i j, h i j < 1
  h_antitone : ∀ i : Fin N_grid, Antitone (h i)
  L_antitone : Antitone (LValFromH h)

namespace ProfileData

def hExt (P : ProfileData) (i : Fin N_grid) : Fin (M_grid + 1) → ℝ :=
  Fin.snoc (P.h i) 0

noncomputable def HFun (P : ProfileData) (j : Fin (M_grid + 1)) (u : ℝ) : ℝ :=
  ∑ i : Fin N_grid, max 0 (min u (uGrid i.succ) - uGrid i.castSucc) * P.hExt i j

noncomputable def aFun (P : ProfileData) (j : Fin M_grid) (u : ℝ) : ℝ :=
  xGrid j.succ * (P.HFun j.castSucc u - P.HFun j.succ u)

noncomputable def TFun (P : ProfileData) (u : ℝ) : ℝ :=
  ∑ j : Fin M_grid, P.aFun j u

noncomputable def speedVal (P : ProfileData) (i : Fin N_grid) : ℝ :=
  ∑ j : Fin M_grid, dxGrid j * P.h i j

noncomputable def cVal (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) : ℝ :=
  xGrid j.succ * (P.hExt i j.castSucc - P.hExt i j.succ)

noncomputable def ellVal (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) : ℝ :=
  ellFromH P.h i j

noncomputable def LVal (P : ProfileData) (i : Fin N_grid) : ℝ :=
  LValFromH P.h i

noncomputable def dVal (P : ProfileData) (i : Fin N_grid) : ℝ :=
  (Fin.snoc P.LVal 0 : Fin (N_grid + 1) → ℝ) i.castSucc -
    (Fin.snoc P.LVal 0 : Fin (N_grid + 1) → ℝ) i.succ

end ProfileData

export ProfileData (hExt HFun aFun TFun speedVal cVal ellVal LVal dVal)

private lemma antitone_snoc_zero {n : ℕ} {f : Fin n → ℝ}
    (hf_nonneg : ∀ i, 0 ≤ f i) (hf_anti : Antitone f) :
    Antitone (Fin.snoc f 0) := by
  intro j₁ j₂
  refine Fin.lastCases ?_ (fun k₂ => ?_) j₂
  · intro _
    rw [Fin.snoc_last]
    refine Fin.lastCases ?_ (fun k₁ => ?_) j₁
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
      exact hf_nonneg k₁
  · revert j₁
    refine Fin.lastCases ?_ (fun k₁ => ?_)
    · intro hle
      exfalso
      have h1 : ((Fin.last n : Fin (n + 1)) : ℕ) ≤ ((k₂.castSucc : Fin (n + 1)) : ℕ) :=
        Fin.le_def.mp hle
      rw [Fin.val_last] at h1
      have h2 : n ≤ (k₂ : ℕ) := h1
      exact absurd h2 (Nat.not_le_of_gt k₂.isLt)
    · intro hle
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hf_anti (Fin.le_def.mpr (Fin.le_def.mp hle))

private lemma hinge_monotone (a b : ℝ) :
    Monotone (fun u : ℝ => max 0 (min u b - a)) := by
  intro u v huv
  refine max_le (le_max_left 0 _) ?_
  refine le_trans ?_ (le_max_right 0 _)
  refine sub_le_sub_right ?_ a
  exact le_min (le_trans (min_le_left u b) huv) (min_le_right u b)

private lemma continuous_sum_univ {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    Continuous (fun u => ∑ i : ι, f i u) := by
  have h : ∀ s : Finset ι, Continuous (fun u => ∑ i ∈ s, f i u) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    | @insert a s ha ih =>
      have heq : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u := by
        ext u
        exact Finset.sum_insert ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

lemma hExt_castSucc (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    P.hExt i j.castSucc = P.h i j := by
  unfold ProfileData.hExt
  rw [Fin.snoc_castSucc]

lemma hExt_last (P : ProfileData) (i : Fin N_grid) :
    P.hExt i ⟨M_grid, by decide⟩ = 0 := by
  have hlast : (⟨M_grid, by decide⟩ : Fin (M_grid + 1)) = Fin.last M_grid := by
    rw [Fin.ext_iff, Fin.val_last]
  rw [hlast]
  unfold ProfileData.hExt
  rw [Fin.snoc_last]

lemma hExt_nonneg (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) :
    0 ≤ P.hExt i j := by
  unfold ProfileData.hExt
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    exact P.h_nonneg i k

lemma hExt_lt_one (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) :
    P.hExt i j < 1 := by
  unfold ProfileData.hExt
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [Fin.snoc_last]
    exact zero_lt_one
  · rw [Fin.snoc_castSucc]
    exact P.h_lt_one i k

lemma hExt_antitone (P : ProfileData) (i : Fin N_grid) :
    Antitone (P.hExt i) :=
  antitone_snoc_zero (P.h_nonneg i) (P.h_antitone i)

lemma HFun_last (P : ProfileData) (u : ℝ) :
    P.HFun ⟨M_grid, by decide⟩ u = 0 := by
  unfold ProfileData.HFun
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [hExt_last P i, mul_zero]

lemma HFun_zero (P : ProfileData) (j : Fin (M_grid + 1)) :
    P.HFun j 0 = 0 := by
  unfold ProfileData.HFun
  refine Finset.sum_eq_zero ?_
  intro i _
  have h1 : 0 ≤ uGrid i.castSucc := uGrid_nonneg i.castSucc
  have h2 : 0 ≤ uGrid i.succ := uGrid_nonneg i.succ
  have hmin : min 0 (uGrid i.succ) = 0 := min_eq_left h2
  have hmax : max 0 (min 0 (uGrid i.succ) - uGrid i.castSucc) = 0 := by
    rw [hmin]
    exact max_eq_left (by linarith)
  rw [hmax, zero_mul]

lemma HFun_nonneg (P : ProfileData) (j : Fin (M_grid + 1)) (u : ℝ) :
    0 ≤ P.HFun j u := by
  unfold ProfileData.HFun
  refine Finset.sum_nonneg ?_
  intro i _
  exact mul_nonneg (le_max_left 0 _) (hExt_nonneg P i j)

lemma HFun_continuous (P : ProfileData) (j : Fin (M_grid + 1)) :
    Continuous (P.HFun j) := by
  change Continuous (fun u : ℝ =>
    ∑ i : Fin N_grid, max 0 (min u (uGrid i.succ) - uGrid i.castSucc) * P.hExt i j)
  refine continuous_sum_univ ?_
  intro i
  have hmin : Continuous (fun u : ℝ => min u (uGrid i.succ)) :=
    continuous_id.min (continuous_const : Continuous (fun _ : ℝ => uGrid i.succ))
  have hsub : Continuous (fun u : ℝ => min u (uGrid i.succ) - uGrid i.castSucc) :=
    hmin.sub (continuous_const : Continuous (fun _ : ℝ => uGrid i.castSucc))
  have hmax : Continuous (fun u : ℝ => max 0 (min u (uGrid i.succ) - uGrid i.castSucc)) :=
    (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))).max hsub
  exact hmax.mul (continuous_const : Continuous (fun _ : ℝ => P.hExt i j))

lemma HFun_monotone (P : ProfileData) (j : Fin (M_grid + 1)) :
    Monotone (P.HFun j) := by
  intro u v huv
  unfold ProfileData.HFun
  refine Finset.sum_le_sum ?_
  intro i _
  exact mul_le_mul_of_nonneg_right
    (hinge_monotone (uGrid i.castSucc) (uGrid i.succ) huv)
    (hExt_nonneg P i j)

lemma HFun_antitone (P : ProfileData) (u : ℝ) :
    Antitone (fun j => P.HFun j u) := by
  intro j₁ j₂ hj
  dsimp only
  unfold ProfileData.HFun
  refine Finset.sum_le_sum ?_
  intro i _
  exact mul_le_mul_of_nonneg_left (hExt_antitone P i hj) (le_max_left 0 _)

lemma aFun_nonneg (P : ProfileData) (j : Fin M_grid) (u : ℝ) :
    0 ≤ P.aFun j u := by
  unfold ProfileData.aFun
  have hdiff : 0 ≤ P.HFun j.castSucc u - P.HFun j.succ u :=
    sub_nonneg.mpr (HFun_antitone P u (Fin.castSucc_le_succ j))
  exact mul_nonneg (le_of_lt (xGrid_succ_pos j)) hdiff

lemma aFun_zero (P : ProfileData) (j : Fin M_grid) :
    P.aFun j 0 = 0 := by
  unfold ProfileData.aFun
  rw [HFun_zero P j.castSucc, HFun_zero P j.succ, sub_self, mul_zero]

lemma aFun_continuous (P : ProfileData) (j : Fin M_grid) :
    Continuous (P.aFun j) := by
  change Continuous (fun u : ℝ => xGrid j.succ * (P.HFun j.castSucc u - P.HFun j.succ u))
  exact (continuous_const : Continuous (fun _ : ℝ => xGrid j.succ)).mul
    ((HFun_continuous P j.castSucc).sub (HFun_continuous P j.succ))

lemma aFun_monotone (P : ProfileData) (j : Fin M_grid) :
    Monotone (P.aFun j) := by
  intro u v huv
  have ha : ∀ w : ℝ, P.aFun j w =
      xGrid j.succ * ∑ i : Fin N_grid,
        max 0 (min w (uGrid i.succ) - uGrid i.castSucc) *
          (P.hExt i j.castSucc - P.hExt i j.succ) := by
    intro w
    unfold ProfileData.aFun ProfileData.HFun
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  rw [ha u, ha v]
  refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (xGrid_succ_pos j))
  refine Finset.sum_le_sum ?_
  intro i _
  have hdiff : 0 ≤ P.hExt i j.castSucc - P.hExt i j.succ :=
    sub_nonneg.mpr (hExt_antitone P i (Fin.castSucc_le_succ j))
  exact mul_le_mul_of_nonneg_right (hinge_monotone (uGrid i.castSucc) (uGrid i.succ) huv) hdiff

lemma TFun_nonneg (P : ProfileData) (u : ℝ) :
    0 ≤ P.TFun u := by
  unfold ProfileData.TFun
  refine Finset.sum_nonneg ?_
  intro j _
  exact aFun_nonneg P j u

lemma TFun_zero (P : ProfileData) :
    P.TFun 0 = 0 := by
  unfold ProfileData.TFun
  refine Finset.sum_eq_zero ?_
  intro j _
  exact aFun_zero P j

lemma TFun_continuous (P : ProfileData) :
    Continuous P.TFun := by
  change Continuous (fun u : ℝ => ∑ j : Fin M_grid, P.aFun j u)
  exact continuous_sum_univ (fun j => aFun_continuous P j)

lemma TFun_monotone (P : ProfileData) :
    Monotone P.TFun := by
  intro u v huv
  unfold ProfileData.TFun
  refine Finset.sum_le_sum ?_
  intro j _
  exact aFun_monotone P j huv

lemma speedVal_nonneg (P : ProfileData) (i : Fin N_grid) :
    0 ≤ P.speedVal i := by
  unfold ProfileData.speedVal
  refine Finset.sum_nonneg ?_
  intro j _
  exact mul_nonneg (le_of_lt (dxGrid_pos j)) (P.h_nonneg i j)

lemma cVal_nonneg (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    0 ≤ P.cVal i j := by
  unfold ProfileData.cVal
  have hdiff : 0 ≤ P.hExt i j.castSucc - P.hExt i j.succ :=
    sub_nonneg.mpr (hExt_antitone P i (Fin.castSucc_le_succ j))
  exact mul_nonneg (le_of_lt (xGrid_succ_pos j)) hdiff

lemma ellVal_eq (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    P.ellVal i j = xGrid j.succ * Real.log ((1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc)) :=
  rfl

lemma ellVal_nonneg (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    0 ≤ P.ellVal i j := by
  rw [ellVal_eq]
  have hle : P.hExt i j.succ ≤ P.hExt i j.castSucc :=
    hExt_antitone P i (Fin.castSucc_le_succ j)
  have hden_pos : 0 < 1 - P.hExt i j.castSucc :=
    sub_pos.mpr (hExt_lt_one P i j.castSucc)
  have hratio : 1 ≤ (1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc) :=
    (one_le_div hden_pos).mpr (by linarith)
  exact mul_nonneg (le_of_lt (xGrid_succ_pos j)) (Real.log_nonneg hratio)

lemma LVal_nonneg (P : ProfileData) (i : Fin N_grid) :
    0 ≤ P.LVal i := by
  change 0 ≤ LValFromH P.h i
  unfold LValFromH
  refine Finset.sum_nonneg ?_
  intro j _
  exact ellVal_nonneg P i j

lemma LVal_snoc_antitone (P : ProfileData) :
    Antitone (Fin.snoc P.LVal 0) :=
  antitone_snoc_zero (fun i => LVal_nonneg P i) P.L_antitone

lemma dVal_nonneg (P : ProfileData) (i : Fin N_grid) :
    0 ≤ P.dVal i := by
  unfold ProfileData.dVal
  exact sub_nonneg.mpr (LVal_snoc_antitone P (Fin.castSucc_le_succ i))

lemma HFun_on_interval (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) {u : ℝ}
    (hu : u ∈ Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :
    P.HFun j u = P.HFun j (uGrid i.castSucc) + (u - uGrid i.castSucc) * P.hExt i j := by
  have hsingle : (u - uGrid i.castSucc) * P.hExt i j =
      ∑ k : Fin N_grid, (if k = i then (u - uGrid i.castSucc) * P.hExt i j else 0) :=
    (Fintype.sum_ite_eq' i (fun _ => (u - uGrid i.castSucc) * P.hExt i j)).symm
  unfold ProfileData.HFun
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rcases lt_trichotomy k i with hki | rfl | hik
  · have hne : k ≠ i := ne_of_lt hki
    have hk_succ_le : k.succ ≤ i.castSucc := by
      rw [Fin.le_def]
      exact Nat.succ_le_of_lt (Fin.lt_def.mp hki)
    have hu_ge : uGrid k.succ ≤ u :=
      le_trans (uGrid_strictMono.monotone hk_succ_le) hu.1
    have h0_ge : uGrid k.succ ≤ uGrid i.castSucc :=
      uGrid_strictMono.monotone hk_succ_le
    rw [ite_eq_right hne, add_zero, min_eq_right hu_ge, min_eq_right h0_ge]
  · have hu_le : u ≤ uGrid k.succ := hu.2
    have h0_le : uGrid k.castSucc ≤ uGrid k.succ :=
      uGrid_strictMono.monotone (Fin.castSucc_le_succ k)
    have hsub_nonneg : 0 ≤ u - uGrid k.castSucc := sub_nonneg.mpr hu.1
    rw [ite_eq_left (rfl : k = k), min_eq_left hu_le, max_eq_right hsub_nonneg,
      min_eq_left h0_le, sub_self, max_self, zero_mul, zero_add]
  · have hne : k ≠ i := ne_of_gt hik
    have hi_succ_le : i.succ ≤ k.castSucc := by
      rw [Fin.le_def]
      exact Nat.succ_le_of_lt (Fin.lt_def.mp hik)
    have hu_le_k : u ≤ uGrid k.castSucc :=
      le_trans hu.2 (uGrid_strictMono.monotone hi_succ_le)
    have h0_le_k : uGrid i.castSucc ≤ uGrid k.castSucc :=
      le_trans hu.1 hu_le_k
    have h1 : min u (uGrid k.succ) - uGrid k.castSucc ≤ 0 := by
      have := min_le_left u (uGrid k.succ)
      linarith
    have h2 : min (uGrid i.castSucc) (uGrid k.succ) - uGrid k.castSucc ≤ 0 := by
      have := min_le_left (uGrid i.castSucc) (uGrid k.succ)
      linarith
    rw [ite_eq_right hne, add_zero, max_eq_left h1, max_eq_left h2]

lemma aFun_on_interval (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) {u : ℝ}
    (hu : u ∈ Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :
    P.aFun j u = P.aFun j (uGrid i.castSucc) + (u - uGrid i.castSucc) * P.cVal i j := by
  unfold ProfileData.aFun ProfileData.cVal
  rw [HFun_on_interval P i j.castSucc hu, HFun_on_interval P i j.succ hu]
  ring

lemma sum_cVal_eq_speedVal (P : ProfileData) (i : Fin N_grid) :
    ∑ j : Fin M_grid, P.cVal i j = P.speedVal i := by
  have h1 : ∑ j : Fin M_grid, P.cVal i j =
      ∑ j : Fin M_grid, xGrid j.succ * (P.hExt i j.castSucc - P.hExt i j.succ) := rfl
  rw [h1, sum_dxGrid_sub (P.hExt i) (hExt_last P i)]
  unfold ProfileData.speedVal
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [hExt_castSucc P i j]

lemma TFun_on_interval (P : ProfileData) (i : Fin N_grid) {u : ℝ}
    (hu : u ∈ Set.Icc (uGrid i.castSucc) (uGrid i.succ)) :
    P.TFun u = P.TFun (uGrid i.castSucc) + (u - uGrid i.castSucc) * P.speedVal i := by
  unfold ProfileData.TFun
  calc
    ∑ j : Fin M_grid, P.aFun j u
        = ∑ j : Fin M_grid, (P.aFun j (uGrid i.castSucc) + (u - uGrid i.castSucc) * P.cVal i j) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          exact aFun_on_interval P i j hu
    _ = (∑ j : Fin M_grid, P.aFun j (uGrid i.castSucc)) +
          ∑ j : Fin M_grid, (u - uGrid i.castSucc) * P.cVal i j := by
          rw [Finset.sum_add_distrib]
    _ = (∑ j : Fin M_grid, P.aFun j (uGrid i.castSucc)) +
          (u - uGrid i.castSucc) * ∑ j : Fin M_grid, P.cVal i j := by
          rw [← Finset.mul_sum]
    _ = (∑ j : Fin M_grid, P.aFun j (uGrid i.castSucc)) +
          (u - uGrid i.castSucc) * P.speedVal i := by
          rw [sum_cVal_eq_speedVal P i]

lemma TFun_hasDerivAt (P : ProfileData) (i : Fin N_grid) {u : ℝ}
    (hu : u ∈ Set.Ioo (uGrid i.castSucc) (uGrid i.succ)) :
    HasDerivAt P.TFun (P.speedVal i) u := by
  have hev : P.TFun =ᶠ[nhds u]
      fun v => P.TFun (uGrid i.castSucc) + (v - uGrid i.castSucc) * P.speedVal i :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun v hv =>
      TFun_on_interval P i ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  have h1 : HasDerivAt (fun v : ℝ => v - uGrid i.castSucc) 1 u :=
    HasDerivAt.sub_const (uGrid i.castSucc) (hasDerivAt_id' u)
  have h2 : HasDerivAt (fun v : ℝ => (v - uGrid i.castSucc) * P.speedVal i)
      (1 * P.speedVal i) u :=
    h1.mul_const (P.speedVal i)
  have h3 : HasDerivAt
      (fun v => P.TFun (uGrid i.castSucc) + (v - uGrid i.castSucc) * P.speedVal i)
      (P.speedVal i) u := by
    simpa only [one_mul] using HasDerivAt.const_add (P.TFun (uGrid i.castSucc)) h2
  exact h3.congr_of_eventuallyEq hev

lemma TFun_eq_dx_sum (P : ProfileData) (u : ℝ) :
    P.TFun u = ∑ j : Fin M_grid, dxGrid j * P.HFun j.castSucc u := by
  have h1 : P.TFun u =
      ∑ j : Fin M_grid, xGrid j.succ * (P.HFun j.castSucc u - P.HFun j.succ u) := rfl
  rw [h1]
  exact sum_dxGrid_sub (fun j => P.HFun j u) (HFun_last P u)

lemma LVal_eq_neg_log_sum (P : ProfileData) (i : Fin N_grid) :
    P.LVal i = ∑ j : Fin M_grid, dxGrid j * (-Real.log (1 - P.h i j)) := by
  let f : Fin (M_grid + 1) → ℝ := fun j => -Real.log (1 - P.hExt i j)
  have hf0 : f ⟨M_grid, by decide⟩ = 0 := by
    dsimp [f]
    rw [hExt_last P i, sub_zero, Real.log_one, neg_zero]
  have hsum :
      P.LVal i = ∑ j : Fin M_grid, xGrid j.succ * (f j.castSucc - f j.succ) := by
    change ∑ j : Fin M_grid, P.ellVal i j = _
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [ellVal_eq]
    have h1 : 1 - P.hExt i j.succ ≠ 0 := (sub_pos.mpr (hExt_lt_one P i j.succ)).ne'
    have h2 : 1 - P.hExt i j.castSucc ≠ 0 := (sub_pos.mpr (hExt_lt_one P i j.castSucc)).ne'
    rw [Real.log_div h1 h2]
    dsimp [f]
    ring
  rw [hsum, sum_dxGrid_sub f hf0]
  refine Finset.sum_congr rfl ?_
  intro j _
  dsimp [f]
  rw [hExt_castSucc P i j]

lemma rGrid_mul_aFun (P : ProfileData) (j : Fin M_grid) (u : ℝ) :
    rGrid j * P.aFun j u = P.HFun j.castSucc u - P.HFun j.succ u := by
  have hx : xGrid j.succ ≠ 0 := (xGrid_succ_pos j).ne'
  unfold ProfileData.aFun
  rw [rGrid_eq j]
  field_simp [hx]

lemma rGrid_mul_cVal (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    rGrid j * P.cVal i j = P.hExt i j.castSucc - P.hExt i j.succ := by
  have hx : xGrid j.succ ≠ 0 := (xGrid_succ_pos j).ne'
  unfold ProfileData.cVal
  rw [rGrid_eq j]
  field_simp [hx]

lemma ellVal_eq_zero_iff (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    P.ellVal i j = 0 ↔ P.cVal i j = 0 := by
  have hx : xGrid j.succ ≠ 0 := (xGrid_succ_pos j).ne'
  have h1 : 0 < 1 - P.hExt i j.succ := sub_pos.mpr (hExt_lt_one P i j.succ)
  have h2 : 0 < 1 - P.hExt i j.castSucc := sub_pos.mpr (hExt_lt_one P i j.castSucc)
  have hratio_pos : 0 < (1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc) := div_pos h1 h2
  rw [ellVal_eq]
  unfold ProfileData.cVal
  rw [mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (hx0 | hlog)
    · exact absurd hx0 hx
    · right
      have hdiv_one : (1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc) = 1 :=
        Real.eq_one_of_pos_of_log_eq_zero hratio_pos hlog
      rw [div_eq_iff h2.ne'] at hdiv_one
      linarith
  · rintro (hx0 | hdiff)
    · exact absurd hx0 hx
    · right
      have heq : (1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc) = 1 := by
        rw [div_eq_iff h2.ne']
        linarith
      rw [heq, Real.log_one]

lemma matched_dilation_coeff_id (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    (1 - P.hExt i j.succ) * ((1 - Real.exp (-rGrid j * P.ellVal i j)) / rGrid j) = P.cVal i j := by
  have hx : xGrid j.succ ≠ 0 := (xGrid_succ_pos j).ne'
  have h1 : 0 < 1 - P.hExt i j.succ := sub_pos.mpr (hExt_lt_one P i j.succ)
  have h2 : 0 < 1 - P.hExt i j.castSucc := sub_pos.mpr (hExt_lt_one P i j.castSucc)
  have hratio_pos : 0 < (1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc) := div_pos h1 h2
  have hprod : rGrid j * P.ellVal i j =
      Real.log ((1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc)) := by
    rw [ellVal_eq, rGrid_eq j]
    field_simp [hx]
  have hexp : Real.exp (-rGrid j * P.ellVal i j) =
      (1 - P.hExt i j.castSucc) / (1 - P.hExt i j.succ) := by
    rw [neg_mul, Real.exp_neg, hprod, Real.exp_log hratio_pos, inv_div]
  rw [hexp, rGrid_eq j]
  unfold ProfileData.cVal
  have h1ne : 1 - P.hExt i j.succ ≠ 0 := h1.ne'
  have hinv : (1 / xGrid j.succ) ≠ 0 := one_div_ne_zero hx
  field_simp [hx, h1ne, hinv]
  ring

end KomlosConjecture.Grid.ProfileTable

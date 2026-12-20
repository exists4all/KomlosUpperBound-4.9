import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Grid.CertificateGrid

def N_grid : ℕ := 160

def M_grid : ℕ := 240

def uGridQ (i : Fin (N_grid + 1)) : ℚ :=
  3 * ((i : ℚ) / N_grid) + 5 * ((i : ℚ) / N_grid) ^ 3

def xGridQ (j : Fin (M_grid + 1)) : ℚ :=
  (3 * (j : ℚ)) / (2 * ((M_grid + M_grid / 10 : ℕ) - (j : ℚ)))

def dxGridQ (j : Fin M_grid) : ℚ :=
  xGridQ j.succ - xGridQ j.castSucc

def rGridQ (j : Fin M_grid) : ℚ :=
  1 / xGridQ j.succ

noncomputable def uGrid (i : Fin (N_grid + 1)) : ℝ :=
  (uGridQ i : ℝ)

noncomputable def xGrid (j : Fin (M_grid + 1)) : ℝ :=
  (xGridQ j : ℝ)

noncomputable def dxGrid (j : Fin M_grid) : ℝ :=
  (dxGridQ j : ℝ)

noncomputable def rGrid (j : Fin M_grid) : ℝ :=
  (rGridQ j : ℝ)

lemma uGridQ_zero : uGridQ 0 = 0 := by
  unfold uGridQ
  have h0 : ((0 : Fin (N_grid + 1)) : ℕ) = 0 := Fin.val_zero _
  rw [h0]
  norm_num [N_grid]

lemma uGrid_zero : uGrid 0 = 0 := by
  rw [uGrid, uGridQ_zero, Rat.cast_zero]

lemma uGridQ_last : uGridQ ⟨N_grid, by decide⟩ = 8 := by
  unfold uGridQ
  have hval : ((⟨N_grid, by decide⟩ : Fin (N_grid + 1)) : ℕ) = N_grid := rfl
  rw [hval]
  norm_num [N_grid]

lemma uGrid_last : uGrid ⟨N_grid, by decide⟩ = 8 := by
  rw [uGrid, uGridQ_last]
  norm_num

lemma uGridQ_strictMono : StrictMono uGridQ := by
  intro i₁ i₂ hij
  have hnat : (i₁ : ℕ) < (i₂ : ℕ) := Fin.lt_def.mp hij
  have hQ : (i₁ : ℚ) < (i₂ : ℚ) := Nat.cast_lt.mpr hnat
  have hN : (N_grid : ℚ) = 160 := by norm_num [N_grid]
  set a : ℚ := (i₁ : ℚ) / N_grid
  set b : ℚ := (i₂ : ℚ) / N_grid
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hb : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hab : a < b := by
    dsimp [a, b]
    rw [hN]
    linarith
  have hdiff : uGridQ i₂ - uGridQ i₁ = (b - a) * (3 + 5 * (b ^ 2 + a * b + a ^ 2)) := by
    unfold uGridQ
    dsimp [a, b]
    ring
  have hfac : 0 < 3 + 5 * (b ^ 2 + a * b + a ^ 2) := by positivity
  have hpos : 0 < uGridQ i₂ - uGridQ i₁ := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hab) hfac
  linarith

lemma uGrid_strictMono : StrictMono uGrid := by
  intro i₁ i₂ hij
  exact Rat.cast_lt.mpr (uGridQ_strictMono hij)

lemma uGridQ_nonneg (i : Fin (N_grid + 1)) : 0 ≤ uGridQ i := by
  have h := uGridQ_strictMono.monotone (Fin.zero_le i)
  rwa [uGridQ_zero] at h

lemma uGrid_nonneg (i : Fin (N_grid + 1)) : 0 ≤ uGrid i := by
  rw [uGrid]
  exact Rat.cast_nonneg.mpr (uGridQ_nonneg i)

lemma uGridQ_le_eight (i : Fin (N_grid + 1)) : uGridQ i ≤ 8 := by
  have hi : i ≤ ⟨N_grid, by decide⟩ := Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)
  have h := uGridQ_strictMono.monotone hi
  rwa [uGridQ_last] at h

lemma uGrid_le_eight (i : Fin (N_grid + 1)) : uGrid i ≤ 8 := by
  have h : (uGridQ i : ℝ) ≤ ((8 : ℚ) : ℝ) := Rat.cast_le.mpr (uGridQ_le_eight i)
  have h8 : ((8 : ℚ) : ℝ) = 8 := by norm_num
  rw [uGrid, ← h8]
  exact h

lemma uGridQ_succ_sub_pos (i : Fin N_grid) : 0 < uGridQ i.succ - uGridQ i.castSucc :=
  sub_pos.mpr (uGridQ_strictMono Fin.castSucc_lt_succ)

lemma uGrid_succ_sub_pos (i : Fin N_grid) : 0 < uGrid i.succ - uGrid i.castSucc :=
  sub_pos.mpr (uGrid_strictMono Fin.castSucc_lt_succ)

lemma xGridQ_zero : xGridQ 0 = 0 := by
  unfold xGridQ
  have h0 : ((0 : Fin (M_grid + 1)) : ℕ) = 0 := Fin.val_zero _
  rw [h0]
  norm_num [M_grid]

lemma xGrid_zero : xGrid 0 = 0 := by
  rw [xGrid, xGridQ_zero, Rat.cast_zero]

lemma xGrid_denom_pos (j : Fin (M_grid + 1)) :
    (0 : ℚ) < 2 * ((M_grid + M_grid / 10 : ℕ) - (j : ℚ)) := by
  have hj : (j : ℕ) ≤ M_grid := Nat.le_of_lt_succ j.isLt
  have hjQ : (j : ℚ) ≤ (M_grid : ℚ) := Nat.cast_le.mpr hj
  have hM1 : (M_grid : ℚ) = 240 := by norm_num [M_grid]
  have hM2 : ((M_grid + M_grid / 10 : ℕ) : ℚ) = 264 := by norm_num [M_grid]
  rw [hM2]
  linarith

lemma xGridQ_strictMono : StrictMono xGridQ := by
  intro j₁ j₂ hij
  have hj_nat : (j₁ : ℕ) < (j₂ : ℕ) := Fin.lt_def.mp hij
  have hj_Q : (j₁ : ℚ) < (j₂ : ℚ) := Nat.cast_lt.mpr hj_nat
  have hM : ((M_grid + M_grid / 10 : ℕ) : ℚ) = 264 := by norm_num [M_grid]
  unfold xGridQ
  rw [div_lt_div_iff₀ (xGrid_denom_pos j₁) (xGrid_denom_pos j₂), hM]
  have hpos : 0 < 1584 * ((j₂ : ℚ) - (j₁ : ℚ)) := by linarith
  have halg :
      (3 * (j₁ : ℚ)) * (2 * (264 - (j₂ : ℚ))) + 1584 * ((j₂ : ℚ) - (j₁ : ℚ)) =
        (3 * (j₂ : ℚ)) * (2 * (264 - (j₁ : ℚ))) := by
    ring
  rw [← halg]
  exact lt_add_of_pos_right _ hpos

lemma xGrid_strictMono : StrictMono xGrid := by
  intro j₁ j₂ hij
  exact Rat.cast_lt.mpr (xGridQ_strictMono hij)

lemma xGridQ_succ_pos (j : Fin M_grid) : 0 < xGridQ j.succ := by
  have h := xGridQ_strictMono (Fin.succ_pos j)
  rwa [xGridQ_zero] at h

lemma xGrid_succ_pos (j : Fin M_grid) : 0 < xGrid j.succ := by
  rw [xGrid]
  exact Rat.cast_pos.mpr (xGridQ_succ_pos j)

lemma dxGridQ_pos (j : Fin M_grid) : 0 < dxGridQ j := by
  rw [dxGridQ]
  exact sub_pos.mpr (xGridQ_strictMono Fin.castSucc_lt_succ)

lemma dxGrid_pos (j : Fin M_grid) : 0 < dxGrid j := by
  rw [dxGrid]
  exact Rat.cast_pos.mpr (dxGridQ_pos j)

lemma rGridQ_pos (j : Fin M_grid) : 0 < rGridQ j := by
  rw [rGridQ]
  exact div_pos zero_lt_one (xGridQ_succ_pos j)

lemma rGrid_pos (j : Fin M_grid) : 0 < rGrid j := by
  rw [rGrid]
  exact Rat.cast_pos.mpr (rGridQ_pos j)

lemma rGridQ_strictAnti : StrictAnti rGridQ := by
  intro j₁ j₂ hij
  rw [rGridQ, rGridQ, one_div_lt_one_div (xGridQ_succ_pos j₂) (xGridQ_succ_pos j₁)]
  exact xGridQ_strictMono (Fin.succ_lt_succ_iff.mpr hij)

lemma rGrid_strictAnti : StrictAnti rGrid := by
  intro j₁ j₂ hij
  exact Rat.cast_lt.mpr (rGridQ_strictAnti hij)

lemma dxGrid_eq (j : Fin M_grid) : dxGrid j = xGrid j.succ - xGrid j.castSucc := by
  rw [dxGrid, dxGridQ, Rat.cast_sub]
  rfl

lemma rGrid_eq (j : Fin M_grid) : rGrid j = 1 / xGrid j.succ := by
  rw [rGrid, rGridQ, Rat.cast_div, Rat.cast_one]
  rfl

lemma sum_dxGrid_sub (f : Fin (M_grid + 1) → ℝ) (hf0 : f ⟨M_grid, by decide⟩ = 0) :
    ∑ j : Fin M_grid, xGrid j.succ * (f j.castSucc - f j.succ) =
      ∑ j : Fin M_grid, dxGrid j * f j.castSucc := by
  have hshift :
      ∑ j : Fin M_grid, xGrid j.succ * f j.succ =
        ∑ j : Fin M_grid, xGrid j.castSucc * f j.castSucc := by
    have h1 := Fin.sum_univ_succ (fun i : Fin (M_grid + 1) => xGrid i * f i)
    have h2 := Fin.sum_univ_castSucc (fun i : Fin (M_grid + 1) => xGrid i * f i)
    have h0 : xGrid 0 * f 0 = 0 := by rw [xGrid_zero, zero_mul]
    have hlast_idx : Fin.last M_grid = ⟨M_grid, by decide⟩ := by
      rw [Fin.ext_iff, Fin.val_last]
    have hlast : xGrid (Fin.last M_grid) * f (Fin.last M_grid) = 0 := by
      rw [hlast_idx, hf0, mul_zero]
    rw [h0, zero_add] at h1
    rw [hlast, add_zero] at h2
    exact h1.symm.trans h2
  calc
    ∑ j : Fin M_grid, xGrid j.succ * (f j.castSucc - f j.succ)
        = ∑ j : Fin M_grid, (xGrid j.succ * f j.castSucc - xGrid j.succ * f j.succ) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            ring
    _ = (∑ j : Fin M_grid, xGrid j.succ * f j.castSucc) -
          ∑ j : Fin M_grid, xGrid j.succ * f j.succ := by
            rw [Finset.sum_sub_distrib]
    _ = (∑ j : Fin M_grid, xGrid j.succ * f j.castSucc) -
          ∑ j : Fin M_grid, xGrid j.castSucc * f j.castSucc := by
            rw [hshift]
    _ = ∑ j : Fin M_grid, (xGrid j.succ * f j.castSucc - xGrid j.castSucc * f j.castSucc) := by
            rw [← Finset.sum_sub_distrib]
    _ = ∑ j : Fin M_grid, dxGrid j * f j.castSucc := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [dxGrid_eq j]
            ring

end KomlosConjecture.Grid.CertificateGrid

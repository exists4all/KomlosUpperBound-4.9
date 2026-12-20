import Main.Grid.CertificateGrid
import Main.Numeric.CertificateData
import Mathlib.Data.List.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Numeric.Cert.RowCheck

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.CertificateData

def checkRowNoninc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b ≤ a) && checkRowNoninc (b :: rest)

def checkRowBounds (r : List ℕ) : Bool :=
  r.all (fun q => decide (5 * q ≤ 4 * qScale))

def checkRow (r : List ℕ) : Bool :=
  (r.length == M_grid) && checkRowBounds r && checkRowNoninc r

lemma checkRowBounds_sound {r : List ℕ} (h : checkRowBounds r = true) {j : ℕ}
    (hj : j < r.length) : 5 * r.getD j 0 ≤ 4 * qScale := by
  induction r generalizing j with
  | nil =>
    simp at hj
  | cons a t ih =>
    unfold checkRowBounds at h
    rw [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ha, ht⟩
    cases j with
    | zero =>
      rw [List.getD_cons_zero]
      exact of_decide_eq_true ha
    | succ k =>
      rw [List.getD_cons_succ]
      have hk : k < t.length := by
        simp only [List.length_cons] at hj
        omega
      exact ih ht hk

lemma checkRowNoninc_succ_le {r : List ℕ} (h : checkRowNoninc r = true) {j : ℕ}
    (hj : j + 1 < r.length) : r.getD (j + 1) 0 ≤ r.getD j 0 := by
  induction r generalizing j with
  | nil =>
    simp at hj
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hj
      omega
    | cons b rest =>
      change (decide (b ≤ a) && checkRowNoninc (b :: rest)) = true at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hab, hrest⟩
      cases j with
      | zero =>
        have hlhs : (a :: b :: rest).getD (0 + 1) 0 = b := by
          rw [List.getD_cons_succ, List.getD_cons_zero]
        have hrhs : (a :: b :: rest).getD 0 0 = a := List.getD_cons_zero
        rw [hlhs, hrhs]
        exact of_decide_eq_true hab
      | succ k =>
        have hlhs : (a :: b :: rest).getD ((k + 1) + 1) 0 = (b :: rest).getD (k + 1) 0 :=
          List.getD_cons_succ
        have hrhs : (a :: b :: rest).getD (k + 1) 0 = (b :: rest).getD k 0 :=
          List.getD_cons_succ
        rw [hlhs, hrhs]
        have hk : k + 1 < (b :: rest).length := by
          rw [List.length_cons] at hj
          omega
        exact ih hrest hk

lemma checkRowNoninc_sound {r : List ℕ} (h : checkRowNoninc r = true) {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) (hj₂ : j₂ < r.length) : r.getD j₂ 0 ≤ r.getD j₁ 0 := by
  revert hj₂
  induction j₂, hle using Nat.le_induction with
  | base =>
    intro _
    exact le_rfl
  | succ k _ ih =>
    intro hk
    have hstep : r.getD (k + 1) 0 ≤ r.getD k 0 := checkRowNoninc_succ_le h hk
    have hprev : r.getD k 0 ≤ r.getD j₁ 0 := ih (Nat.lt_of_succ_lt hk)
    exact le_trans hstep hprev

lemma checkRow_sound {r : List ℕ} (h : checkRow r = true) :
    r.length = M_grid ∧
    (∀ j : Fin M_grid, 5 * r.getD j.val 0 ≤ 4 * qScale) ∧
    (∀ j : Fin M_grid, r.getD j.val 0 < qScale) ∧
    Antitone (fun j : Fin M_grid => r.getD j.val 0) := by
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hlen, hbounds⟩, hnoninc⟩
  have h5 : ∀ j : Fin M_grid, 5 * r.getD j.val 0 ≤ 4 * qScale := by
    intro j
    exact checkRowBounds_sound hbounds (by rw [hlen]; exact j.isLt)
  have hlt : ∀ j : Fin M_grid, r.getD j.val 0 < qScale := by
    intro j
    have hq := h5 j
    have hscale : qScale = 10000000 := rfl
    omega
  refine ⟨hlen, h5, hlt, ?_⟩
  intro j₁ j₂ hj
  exact checkRowNoninc_sound hnoninc (Fin.le_def.mp hj) (by rw [hlen]; exact j₂.isLt)

lemma antitone_of_succ_le_fin {n : ℕ} {α : Type*} [Preorder α] {f : Fin n → α}
    (h : ∀ i : ℕ, (hi : i + 1 < n) → f ⟨i + 1, hi⟩ ≤ f ⟨i, Nat.lt_of_succ_lt hi⟩) :
    Antitone f := by
  intro a b hab
  have hle : ∀ k : ℕ, a.val ≤ k → ∀ hk : k < n, f ⟨k, hk⟩ ≤ f a := by
    intro k hle_k
    induction k, hle_k using Nat.le_induction with
    | base =>
      intro hk
      have h_eq : (⟨a.val, hk⟩ : Fin n) = a := Fin.ext rfl
      rw [h_eq]
    | succ k _ ih =>
      intro hk
      have hstep : f ⟨k + 1, hk⟩ ≤ f ⟨k, Nat.lt_of_succ_lt hk⟩ := h k hk
      have hprev : f ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ f a := ih (Nat.lt_of_succ_lt hk)
      exact le_trans hstep hprev
  have hfb : (⟨b.val, b.isLt⟩ : Fin n) = b := Fin.ext rfl
  rw [← hfb]
  exact hle b.val (Fin.le_def.mp hab) b.isLt

lemma qVal_eq_row_getD (i : Fin N_grid) (r : List ℕ) (hr : qRows.getD i.val [] = r)
    (j : Fin M_grid) : qVal i j = r.getD j.val 0 := by
  unfold qVal
  change (qRows.getD i.val []).getD j.val 0 = r.getD j.val 0
  rw [hr]

lemma hReal_eq_qVal_div (i : Fin N_grid) (j : Fin M_grid) :
    hReal i j = (qVal i j : ℝ) / (qScale : ℝ) := by
  unfold hReal hRat
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

lemma hReal_nonneg (i : Fin N_grid) (j : Fin M_grid) : 0 ≤ hReal i j := by
  rw [hReal_eq_qVal_div]
  positivity

lemma hReal_lt_one_of_qVal_lt {i : Fin N_grid} {j : Fin M_grid} (hq : qVal i j < qScale) :
    hReal i j < 1 := by
  have hscale_pos : (0 : ℝ) < (qScale : ℝ) := by
    have h0 : 0 < qScale := by
      unfold qScale
      omega
    exact Nat.cast_pos.mpr h0
  have hq_real : (qVal i j : ℝ) < (qScale : ℝ) := Nat.cast_lt.mpr hq
  rw [hReal_eq_qVal_div]
  exact (div_lt_one hscale_pos).mpr hq_real

lemma hReal_antitone_of_qVal_antitone {i : Fin N_grid}
    (hq : Antitone (fun j : Fin M_grid => qVal i j)) : Antitone (hReal i) := by
  change Antitone (fun j : Fin M_grid => hReal i j)
  intro j₁ j₂ hj
  have hle : qVal i j₂ ≤ qVal i j₁ := hq hj
  calc
    hReal i j₂ = (qVal i j₂ : ℝ) / (qScale : ℝ) := hReal_eq_qVal_div i j₂
    _ ≤ (qVal i j₁ : ℝ) / (qScale : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg qScale)
    _ = hReal i j₁ := (hReal_eq_qVal_div i j₁).symm

end KomlosConjecture.Numeric.Cert.RowCheck

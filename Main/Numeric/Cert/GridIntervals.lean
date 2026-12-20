import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Mathlib.Data.List.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace KomlosConjecture.Numeric.Cert.GridIntervals

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals

/-!
# Certified Interval Precomputations for the Certificate Grid

Precomputes certified `Interval` enclosures for the global square-root-of-`π` constants and the
discretized grid lists (`uGrid`, `du`, `xGrid`, `dxGrid`, `rGrid`, `rGrid^2`), together with
positivity/nonnegativity checks and the time-step upper bound `du ≤ 1 / 2`.
-/

/-! ## 1. Global Constants -/

def twoDivPiInterval : Interval :=
  divPos (ofInt 2) piInterval

def twoMulPiInterval : Interval :=
  mul (ofInt 2) piInterval

def sqrtTwoDivPiInterval : Interval :=
  sqrt twoDivPiInterval

def sqrtTwoPiInterval : Interval :=
  sqrt twoMulPiInterval

def invSqrtTwoPiInterval : Interval :=
  divPos (ofInt 1) sqrtTwoPiInterval

/-! ## 2. Grid Interval Lists -/

def uIntList : List Interval :=
  List.ofFn (fun i : Fin (N_grid + 1) => ofRat (uGridQ i))

def duIntList : List Interval :=
  List.ofFn (fun i : Fin N_grid => ofRat (uGridQ i.succ - uGridQ i.castSucc))

def xIntList : List Interval :=
  List.ofFn (fun j : Fin M_grid => ofRat (xGridQ j.succ))

def dxIntList : List Interval :=
  List.ofFn (fun j : Fin M_grid => ofRat (dxGridQ j))

def rIntList : List Interval :=
  List.ofFn (fun j : Fin M_grid => ofRat (rGridQ j))

def rSqIntList : List Interval :=
  List.ofFn (fun j : Fin M_grid => ofRat (rGridQ j ^ 2))

/-! ## 3. Positivity & Soundness of Global Constants -/

lemma piInterval_lo_pos : 0 < piInterval.lo := by
  decide

lemma twoDivPiInterval_lo_nonneg : 0 ≤ twoDivPiInterval.lo := by
  decide

private lemma twoMulPiInterval_lo_pos : 0 < twoMulPiInterval.lo := by
  decide

lemma twoMulPiInterval_lo_nonneg : 0 ≤ twoMulPiInterval.lo :=
  twoMulPiInterval_lo_pos.le

lemma sqrtTwoPiInterval_lo_pos : 0 < sqrtTwoPiInterval.lo := by
  have hpos : 0 < twoMulPiInterval.lo := twoMulPiInterval_lo_pos
  have htoNat : 1 ≤ twoMulPiInterval.lo.toNat := by
    have h : (0 : ℤ) < (twoMulPiInterval.lo.toNat : ℤ) := by
      rwa [Int.toNat_of_nonneg hpos.le]
    exact Nat.succ_le_of_lt (Int.natCast_pos.mp h)
  have hge4 : (4 : ℝ) ≤ ((twoMulPiInterval.lo.toNat * Q_den : ℕ) : ℝ) := by
    have hQ4 : 4 ≤ Q_den := by norm_num [Q_den]
    have hnat : 4 ≤ twoMulPiInterval.lo.toNat * Q_den := by
      calc
        4 = 1 * 4 := by norm_num
        _ ≤ twoMulPiInterval.lo.toNat * Q_den := Nat.mul_le_mul htoNat hQ4
    simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hnat
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hle : (2 : ℝ) ≤ ((Nat.sqrt (twoMulPiInterval.lo.toNat * Q_den) : ℕ) : ℝ) + 1 := by
    rw [hsqrt4]
    exact (Real.sqrt_le_sqrt hge4).trans Real.real_sqrt_le_nat_sqrt_succ
  have hposR : (0 : ℝ) < ((Nat.sqrt (twoMulPiInterval.lo.toNat * Q_den) : ℕ) : ℝ) := by
    linarith
  have hnat_pos : 0 < Nat.sqrt (twoMulPiInterval.lo.toNat * Q_den) :=
    Nat.cast_pos.mp hposR
  dsimp [sqrtTwoPiInterval, sqrt]
  exact Int.natCast_pos.mpr hnat_pos

lemma sqrtTwoDivPiInterval_sound :
    Contains sqrtTwoDivPiInterval (Real.sqrt (2 / Real.pi)) := by
  have h2 : Contains (ofInt 2) (2 : ℝ) := by
    simpa only [Int.cast_ofNat] using ofInt_sound 2
  have hdiv : Contains twoDivPiInterval (2 / Real.pi) :=
    divPos_sound piInterval_lo_pos h2 piInterval_sound
  exact sqrt_sound twoDivPiInterval_lo_nonneg hdiv

lemma sqrtTwoPiInterval_sound :
    Contains sqrtTwoPiInterval (Real.sqrt (2 * Real.pi)) := by
  have h2 : Contains (ofInt 2) (2 : ℝ) := by
    simpa only [Int.cast_ofNat] using ofInt_sound 2
  have hmul : Contains twoMulPiInterval (2 * Real.pi) :=
    mul_sound h2 piInterval_sound
  exact sqrt_sound twoMulPiInterval_lo_nonneg hmul

lemma invSqrtTwoPiInterval_sound :
    Contains invSqrtTwoPiInterval (1 / Real.sqrt (2 * Real.pi)) := by
  have h1 : Contains (ofInt 1) (1 : ℝ) := by
    simpa only [Int.cast_one] using ofInt_sound 1
  exact divPos_sound sqrtTwoPiInterval_lo_pos h1 sqrtTwoPiInterval_sound

/-! ## 4. Lengths and Entry Soundness of Grid Lists -/

private lemma getD_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

lemma uIntList_length : uIntList.length = N_grid + 1 := by
  rw [uIntList, List.length_ofFn]

lemma uIntList_sound :
    ∀ i : Fin (N_grid + 1), Contains (uIntList.getD i.val (ofInt 0)) (uGrid i) := by
  intro i
  rw [uIntList, getD_ofFn, uGrid]
  exact ofRat_sound (uGridQ i)

lemma duIntList_length : duIntList.length = N_grid := by
  rw [duIntList, List.length_ofFn]

lemma duIntList_sound :
    ∀ i : Fin N_grid,
      Contains (duIntList.getD i.val (ofInt 0)) (uGrid i.succ - uGrid i.castSucc) := by
  intro i
  rw [duIntList, getD_ofFn, uGrid, uGrid, ← Rat.cast_sub]
  exact ofRat_sound (uGridQ i.succ - uGridQ i.castSucc)

lemma xIntList_length : xIntList.length = M_grid := by
  rw [xIntList, List.length_ofFn]

lemma xIntList_sound :
    ∀ j : Fin M_grid, Contains (xIntList.getD j.val (ofInt 0)) (xGrid j.succ) := by
  intro j
  rw [xIntList, getD_ofFn, xGrid]
  exact ofRat_sound (xGridQ j.succ)

lemma dxIntList_length : dxIntList.length = M_grid := by
  rw [dxIntList, List.length_ofFn]

lemma dxIntList_sound :
    ∀ j : Fin M_grid, Contains (dxIntList.getD j.val (ofInt 0)) (dxGrid j) := by
  intro j
  rw [dxIntList, getD_ofFn, dxGrid]
  exact ofRat_sound (dxGridQ j)

lemma rIntList_length : rIntList.length = M_grid := by
  rw [rIntList, List.length_ofFn]

lemma rIntList_sound :
    ∀ j : Fin M_grid, Contains (rIntList.getD j.val (ofInt 0)) (rGrid j) := by
  intro j
  rw [rIntList, getD_ofFn, rGrid]
  exact ofRat_sound (rGridQ j)

lemma rSqIntList_length : rSqIntList.length = M_grid := by
  rw [rSqIntList, List.length_ofFn]

lemma rSqIntList_sound :
    ∀ j : Fin M_grid, Contains (rSqIntList.getD j.val (ofInt 0)) (rGrid j ^ 2) := by
  intro j
  rw [rSqIntList, getD_ofFn, rGrid, ← Rat.cast_pow]
  exact ofRat_sound (rGridQ j ^ 2)

/-! ## 5. Time-Step Upper Bound and Nonnegativity Checks -/

lemma uGrid_step_le_half (i : Fin N_grid) : uGrid i.succ - uGrid i.castSucc ≤ 1 / 2 := by
  have hN : (N_grid : ℚ) = 160 := by norm_num [N_grid]
  have hiN : (i : ℚ) + 1 ≤ (N_grid : ℚ) := by
    have h : (i : ℕ) + 1 ≤ N_grid := i.isLt
    exact_mod_cast h
  set a : ℚ := (i : ℚ) / 160
  set b : ℚ := a + 1 / 160
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    linarith
  have hba : b = a + 1 / 160 := rfl
  have hb2 : b ^ 2 = a ^ 2 + (1 / 80 : ℚ) * a + 1 / 25600 := by
    have hconst : (1 / 160 : ℚ) * (1 / 160) = 1 / 25600 := by norm_num
    rw [hba, sq, sq, add_mul, mul_add, mul_add, mul_comm a (1 / 160), hconst]
    linarith
  have hb3 : b ^ 3 = a ^ 3 + (3 / 160 : ℚ) * a ^ 2 + (3 / 25600 : ℚ) * a + 1 / 4096000 := by
    have haa : (1 / 80 : ℚ) * a * a = (1 / 80 : ℚ) * a ^ 2 := by
      rw [mul_assoc, ← sq]
    have ha2_mul : a ^ 2 * (1 / 160 : ℚ) = (1 / 160 : ℚ) * a ^ 2 := mul_comm _ _
    have ha_mul1 : (1 / 80 : ℚ) * a * (1 / 160 : ℚ) = (1 / 12800 : ℚ) * a := by
      rw [mul_right_comm]
      norm_num
    have ha_mul2 : (1 / 25600 : ℚ) * (1 / 160 : ℚ) = 1 / 4096000 := by norm_num
    rw [pow_succ b 2, hb2, hba, add_mul, add_mul, mul_add, mul_add, mul_add,
      ← pow_succ a 2, haa, ha2_mul, ha_mul1, ha_mul2]
    linarith
  have ha2_le : a ^ 2 ≤ 1 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right ha1 ha0).trans (by linarith)
  have hsucc : ((i.succ : Fin (N_grid + 1)) : ℚ) / N_grid = b := by
    rw [Fin.val_succ, Nat.cast_add, Nat.cast_one, hN, add_div]
  have hcast : ((i.castSucc : Fin (N_grid + 1)) : ℚ) / N_grid = a := by
    rw [Fin.val_castSucc, hN]
  have hQ : uGridQ i.succ - uGridQ i.castSucc ≤ 1 / 2 := by
    unfold uGridQ
    rw [hsucc, hcast, hb3, hba]
    linarith
  rw [uGrid, uGrid, ← Rat.cast_sub]
  have hhalf : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  rw [← hhalf]
  exact Rat.cast_le.mpr hQ

lemma ofRat_lo_nonneg_of_nonneg {q : ℚ} (hq : 0 ≤ q) : 0 ≤ (ofRat q).lo := by
  dsimp [ofRat, floorDiv]
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hQ : (0 : ℤ) ≤ (Q_den : ℤ) := Q_den_pos_int.le
  have hden : (0 : ℤ) ≤ (q.den : ℤ) := Int.natCast_nonneg q.den
  exact Int.ediv_nonneg (mul_nonneg hnum hQ) hden

lemma dxIntList_lo_nonneg (j : Fin M_grid) : 0 ≤ (dxIntList.getD j.val (ofInt 0)).lo := by
  rw [dxIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (dxGridQ_pos j).le

lemma xIntList_lo_nonneg (j : Fin M_grid) : 0 ≤ (xIntList.getD j.val (ofInt 0)).lo := by
  rw [xIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (xGridQ_succ_pos j).le

lemma rIntList_lo_nonneg (j : Fin M_grid) : 0 ≤ (rIntList.getD j.val (ofInt 0)).lo := by
  rw [rIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (rGridQ_pos j).le

lemma rSqIntList_lo_nonneg (j : Fin M_grid) : 0 ≤ (rSqIntList.getD j.val (ofInt 0)).lo := by
  rw [rSqIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (sq_nonneg (rGridQ j))

end KomlosConjecture.Numeric.Cert.GridIntervals

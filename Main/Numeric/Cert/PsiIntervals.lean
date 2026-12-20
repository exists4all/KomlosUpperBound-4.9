import Main.Grid.CertificateGrid
import Main.Init.PsiFunction
import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Main.Numeric.ScalarComparison
import Main.Numeric.Cert.FastExp
import Main.Numeric.Cert.GridIntervals
import Mathlib.Data.List.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Numeric.Cert.PsiIntervals

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Init.PsiFunction
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Numeric.Cert.FastExp
open KomlosConjecture.Numeric.Cert.GridIntervals

/-!
# Certified Interval Evaluators for `ψ`, `ψ'`, `gTail`, and Region II Boxes

Provides certified `Interval` evaluators and soundness proofs for single-coordinate grid values
(`psi (xGrid j.succ) 1`, `psiDeriv (xGrid j.succ) 1`, `psiDeriv (xGrid j.succ) (1 / 50)`,
`gTail (min 3 ((5 / 4) * (rGrid j) ^ 2))`), sequential `List` operations (`adjDiffList`,
`dotList`, `r2ExpSumList`), and the Region II box-sum checker (`checkRegion2Box`,
`checkRegion2List`).
-/

private lemma getD_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

/-! ## 1. Single-Coordinate Enclosures & Grid Evaluation Lists -/

private def sqrt50Interval : Interval :=
  sqrt (ofInt 50)

private lemma sqrt50Interval_sound : Contains sqrt50Interval (Real.sqrt 50) := by
  have h50_lo : 0 ≤ (ofInt 50).lo := by
    dsimp [ofInt]
    positivity
  have h50 : Contains (ofInt 50) (50 : ℝ) := by
    simpa only [Int.cast_ofNat] using ofInt_sound 50
  dsimp only [sqrt50Interval]
  exact sqrt_sound h50_lo h50

def psiAtOneInt (j : Fin M_grid) : Interval :=
  let rI := rIntList.getD j.val (ofInt 0)
  let xI := xIntList.getD j.val (ofInt 0)
  let front := mul (mul sqrtTwoDivPiInterval xI) (expNegFast (ofRat (rGridQ j ^ 2 / 2)))
  if rI.hi ≤ 8 * (Q_den : ℤ) then
    let val := add (sub front (ofInt 1)) (mul sqrtTwoDivPiInterval (gaussIntInterval rI))
    { lo := max 0 val.lo, hi := val.hi }
  else
    { lo := 0, hi := front.hi }

def psiDerivAtOneInt (j : Fin M_grid) : Interval :=
  let xI := xIntList.getD j.val (ofInt 0)
  mul (mul xI invSqrtTwoPiInterval) (expNegFast (ofRat (rGridQ j ^ 2 / 2)))

def psiDerivAt1_50Int (j : Fin M_grid) : Interval :=
  let xI := xIntList.getD j.val (ofInt 0)
  mul (mul (mul xI sqrt50Interval) invSqrtTwoPiInterval)
    (expNegFast (ofRat (25 * rGridQ j ^ 2)))

def gMin3Int (j : Fin M_grid) : Interval :=
  gInterval (ofRat (min 3 ((5 / 4 : ℚ) * rGridQ j ^ 2)))

def psiAtOneList : List Interval :=
  List.ofFn psiAtOneInt

def psiDerivAtOneList : List Interval :=
  List.ofFn psiDerivAtOneInt

def psiDerivAt1_50List : List Interval :=
  List.ofFn psiDerivAt1_50Int

def gMin3List : List Interval :=
  List.ofFn gMin3Int

def xInvSqrtTwoPiList : List Interval :=
  List.ofFn (fun j : Fin M_grid => mul (xIntList.getD j.val (ofInt 0)) invSqrtTwoPiInterval)

lemma psiAtOneInt_sound (j : Fin M_grid) :
    Contains (psiAtOneInt j) (psi (xGrid j.succ) 1) := by
  have hx_pos : 0 < xGrid j.succ := xGrid_succ_pos j
  have hr_eq : rGrid j = 1 / xGrid j.succ := rGrid_eq j
  have harg : -((rGridQ j ^ 2 / 2 : ℚ) : ℝ) = -(1 / xGrid j.succ) ^ 2 / 2 := by
    have hq : ((rGridQ j ^ 2 / 2 : ℚ) : ℝ) = (rGrid j) ^ 2 / 2 := by
      rw [rGrid]
      push_cast
      rfl
    rw [hq, hr_eq]
    ring
  have hq_nonneg : (0 : ℚ) ≤ rGridQ j ^ 2 / 2 := by positivity
  have hexp :
      Contains (expNegFast (ofRat (rGridQ j ^ 2 / 2)))
        (Real.exp (-(1 / xGrid j.succ) ^ 2 / 2)) := by
    rw [← harg]
    exact expNegFast_sound (ofRat_lo_nonneg_of_nonneg hq_nonneg) (ofRat_sound _)
  have hfront :
      Contains
        (mul (mul sqrtTwoDivPiInterval (xIntList.getD j.val (ofInt 0)))
          (expNegFast (ofRat (rGridQ j ^ 2 / 2))))
        (Real.sqrt (2 / Real.pi) * xGrid j.succ *
          Real.exp (-(1 / xGrid j.succ) ^ 2 / 2)) :=
    mul_sound (mul_sound sqrtTwoDivPiInterval_sound (xIntList_sound j)) hexp
  by_cases hcond : (rIntList.getD j.val (ofInt 0)).hi ≤ 8 * (Q_den : ℤ)
  · simp only [psiAtOneInt, hcond, ↓reduceIte]
    have hgauss :
        Contains (gaussIntInterval (rIntList.getD j.val (ofInt 0)))
          (∫ t in (0 : ℝ)..(1 / xGrid j.succ), Real.exp (-t ^ 2 / 2)) := by
      rw [← hr_eq]
      exact gaussIntInterval_sound (rIntList_lo_nonneg j) hcond (rIntList_sound j)
    have h1 : Contains (ofInt 1) (1 : ℝ) := by
      simpa only [Int.cast_one] using ofInt_sound 1
    have hval :
        Contains
          (add
            (sub
              (mul (mul sqrtTwoDivPiInterval (xIntList.getD j.val (ofInt 0)))
                (expNegFast (ofRat (rGridQ j ^ 2 / 2))))
              (ofInt 1))
            (mul sqrtTwoDivPiInterval (gaussIntInterval (rIntList.getD j.val (ofInt 0)))))
          (psi (xGrid j.succ) 1) := by
      rw [psi_at_one_integral hx_pos]
      exact add_sound (sub_sound hfront h1) (mul_sound sqrtTwoDivPiInterval_sound hgauss)
    constructor
    · dsimp only
      by_cases hmax :
          0 ≤ (add
            (sub
              (mul (mul sqrtTwoDivPiInterval (xIntList.getD j.val (ofInt 0)))
                (expNegFast (ofRat (rGridQ j ^ 2 / 2))))
              (ofInt 1))
            (mul sqrtTwoDivPiInterval (gaussIntInterval (rIntList.getD j.val (ofInt 0))))).lo
      · rw [max_eq_right hmax]
        exact hval.1
      · rw [max_eq_left (le_of_not_ge hmax)]
        simpa only [Int.cast_zero, zero_div] using psi_nonneg (xGrid j.succ) 1
    · exact hval.2
  · simp only [psiAtOneInt, hcond, ↓reduceIte]
    constructor
    · dsimp only
      simpa only [Int.cast_zero, zero_div] using psi_nonneg (xGrid j.succ) 1
    · exact (psi_at_one_le hx_pos).trans hfront.2

lemma psiDerivAtOneInt_sound (j : Fin M_grid) :
    Contains (psiDerivAtOneInt j) (psiDeriv (xGrid j.succ) 1) := by
  have hx_pos : 0 < xGrid j.succ := xGrid_succ_pos j
  have hr_eq : rGrid j = 1 / xGrid j.succ := rGrid_eq j
  have harg : -((rGridQ j ^ 2 / 2 : ℚ) : ℝ) = -1 / (2 * 1 * xGrid j.succ ^ 2) := by
    have hq : ((rGridQ j ^ 2 / 2 : ℚ) : ℝ) = (rGrid j) ^ 2 / 2 := by
      rw [rGrid]
      push_cast
      rfl
    rw [hq, hr_eq, div_pow, one_pow]
    field_simp [hx_pos.ne']
  have hval :
      psiDeriv (xGrid j.succ) 1 =
        xGrid j.succ * (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((rGridQ j ^ 2 / 2 : ℚ) : ℝ)) := by
    unfold psiDeriv
    rw [mul_one, harg, div_eq_mul_one_div]
  rw [hval]
  have hq_nonneg : (0 : ℚ) ≤ rGridQ j ^ 2 / 2 := by positivity
  have hexp :
      Contains (expNegFast (ofRat (rGridQ j ^ 2 / 2)))
        (Real.exp (-((rGridQ j ^ 2 / 2 : ℚ) : ℝ))) :=
    expNegFast_sound (ofRat_lo_nonneg_of_nonneg hq_nonneg) (ofRat_sound _)
  exact mul_sound (mul_sound (xIntList_sound j) invSqrtTwoPiInterval_sound) hexp

lemma psiDerivAt1_50Int_sound (j : Fin M_grid) :
    Contains (psiDerivAt1_50Int j) (psiDeriv (xGrid j.succ) (1 / 50)) := by
  have hx_pos : 0 < xGrid j.succ := xGrid_succ_pos j
  have hr_eq : rGrid j = 1 / xGrid j.succ := rGrid_eq j
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsqrt :
      Real.sqrt (2 * Real.pi * (1 / 50)) = Real.sqrt (2 * Real.pi) / Real.sqrt 50 := by
    rw [show (2 * Real.pi * (1 / 50) : ℝ) = (2 * Real.pi) / 50 by ring,
      Real.sqrt_div h2pi_nonneg]
  have hsq2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq50_ne : Real.sqrt 50 ≠ 0 :=
    (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hfront :
      xGrid j.succ / Real.sqrt (2 * Real.pi * (1 / 50)) =
        xGrid j.succ * Real.sqrt 50 * (1 / Real.sqrt (2 * Real.pi)) := by
    rw [hsqrt]
    field_simp [hsq2pi_ne, hsq50_ne]
  have harg : -((25 * rGridQ j ^ 2 : ℚ) : ℝ) = -1 / (2 * (1 / 50) * xGrid j.succ ^ 2) := by
    have hq : ((25 * rGridQ j ^ 2 : ℚ) : ℝ) = 25 * (rGrid j) ^ 2 := by
      rw [rGrid]
      push_cast
      rfl
    rw [hq, hr_eq, div_pow, one_pow]
    field_simp [hx_pos.ne']
    ring
  have hval :
      psiDeriv (xGrid j.succ) (1 / 50) =
        xGrid j.succ * Real.sqrt 50 * (1 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-((25 * rGridQ j ^ 2 : ℚ) : ℝ)) := by
    unfold psiDeriv
    rw [hfront, harg]
  rw [hval]
  have hq_nonneg : (0 : ℚ) ≤ 25 * rGridQ j ^ 2 := by positivity
  have hexp :
      Contains (expNegFast (ofRat (25 * rGridQ j ^ 2)))
        (Real.exp (-((25 * rGridQ j ^ 2 : ℚ) : ℝ))) :=
    expNegFast_sound (ofRat_lo_nonneg_of_nonneg hq_nonneg) (ofRat_sound _)
  exact mul_sound
    (mul_sound (mul_sound (xIntList_sound j) sqrt50Interval_sound) invSqrtTwoPiInterval_sound)
    hexp

lemma gMin3Int_sound (j : Fin M_grid) :
    Contains (gMin3Int j) (gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2))) := by
  let q : ℚ := min (3 : ℚ) ((5 / 4 : ℚ) * rGridQ j ^ 2)
  have hq_nonneg : 0 ≤ q := le_min (by norm_num) (by positivity)
  have hlo : 0 ≤ (ofRat q).lo := ofRat_lo_nonneg_of_nonneg hq_nonneg
  have hcast : (q : ℝ) = min (3 : ℝ) ((5 / 4 : ℝ) * (rGrid j) ^ 2) := by
    have hr : (((5 / 4 : ℚ) * rGridQ j ^ 2 : ℚ) : ℝ) = (5 / 4 : ℝ) * (rGrid j) ^ 2 := by
      rw [rGrid]
      push_cast
      rfl
    dsimp [q]
    by_cases h : (3 : ℚ) ≤ (5 / 4 : ℚ) * rGridQ j ^ 2
    · have hR : (3 : ℝ) ≤ (5 / 4 : ℝ) * (rGrid j) ^ 2 := by
        rw [← hr]
        exact_mod_cast h
      rw [min_eq_left h, min_eq_left hR]
      norm_num
    · have h' : (5 / 4 : ℚ) * rGridQ j ^ 2 ≤ 3 := le_of_not_ge h
      have hR : (5 / 4 : ℝ) * (rGrid j) ^ 2 ≤ 3 := by
        rw [← hr]
        exact_mod_cast h'
      rw [min_eq_right h', min_eq_right hR, hr]
  have hg : Contains (gInterval (ofRat q)) (((q : ℝ) - 1) * Real.exp (-(q : ℝ) / 2)) :=
    gInterval_sound hlo (ofRat_sound q)
  rw [hcast] at hg
  unfold gTail
  exact hg

lemma psiAtOneList_length : psiAtOneList.length = M_grid := by
  rw [psiAtOneList, List.length_ofFn]

lemma psiAtOneList_sound :
    ∀ j : Fin M_grid, Contains (psiAtOneList.getD j.val (ofInt 0)) (psi (xGrid j.succ) 1) := by
  intro j
  rw [psiAtOneList, getD_ofFn]
  exact psiAtOneInt_sound j

lemma psiDerivAtOneList_length : psiDerivAtOneList.length = M_grid := by
  rw [psiDerivAtOneList, List.length_ofFn]

lemma psiDerivAtOneList_sound :
    ∀ j : Fin M_grid,
      Contains (psiDerivAtOneList.getD j.val (ofInt 0)) (psiDeriv (xGrid j.succ) 1) := by
  intro j
  rw [psiDerivAtOneList, getD_ofFn]
  exact psiDerivAtOneInt_sound j

lemma psiDerivAt1_50List_length : psiDerivAt1_50List.length = M_grid := by
  rw [psiDerivAt1_50List, List.length_ofFn]

lemma psiDerivAt1_50List_sound :
    ∀ j : Fin M_grid,
      Contains (psiDerivAt1_50List.getD j.val (ofInt 0)) (psiDeriv (xGrid j.succ) (1 / 50)) := by
  intro j
  rw [psiDerivAt1_50List, getD_ofFn]
  exact psiDerivAt1_50Int_sound j

lemma gMin3List_length : gMin3List.length = M_grid := by
  rw [gMin3List, List.length_ofFn]

lemma gMin3List_sound :
    ∀ j : Fin M_grid,
      Contains (gMin3List.getD j.val (ofInt 0)) (gTail (min 3 ((5 / 4 : ℝ) * (rGrid j) ^ 2))) := by
  intro j
  rw [gMin3List, getD_ofFn]
  exact gMin3Int_sound j

lemma xInvSqrtTwoPiList_length : xInvSqrtTwoPiList.length = M_grid := by
  rw [xInvSqrtTwoPiList, List.length_ofFn]

lemma xInvSqrtTwoPiList_sound :
    ∀ j : Fin M_grid,
      Contains (xInvSqrtTwoPiList.getD j.val (ofInt 0)) (xGrid j.succ / Real.sqrt (2 * Real.pi)) := by
  intro j
  rw [xInvSqrtTwoPiList, getD_ofFn, div_eq_mul_one_div]
  exact mul_sound (xIntList_sound j) invSqrtTwoPiInterval_sound

/-! ## 2. Sequential `List` Helpers & Soundness -/

def adjDiffList : List Interval → List Interval
  | a :: b :: rest => sub a b :: adjDiffList (b :: rest)
  | _ => []

lemma adjDiffList_length (l : List Interval) : (adjDiffList l).length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      simp only [adjDiffList, List.length_cons] at ih ⊢
      omega

private lemma adjDiffList_sound_aux :
    ∀ (n : ℕ) (l : List Interval) (f : Fin (n + 1) → ℝ),
      l.length = n + 1 →
      (∀ i : Fin (n + 1), Contains (l.getD i.val (ofInt 0)) (f i)) →
      ∀ j : Fin n, Contains ((adjDiffList l).getD j.val (ofInt 0)) (f j.castSucc - f j.succ) := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ j
    exact j.elim0
  | succ n ih =>
    intro l f hl hf
    cases l with
    | nil =>
      simp only [List.length_nil] at hl
      omega
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hl
        omega
      | cons b rest =>
        intro j
        refine Fin.cases ?_ ?_ j
        · dsimp only [adjDiffList]
          rw [Fin.val_zero, List.getD_cons_zero]
          have h0 : Contains a (f (0 : Fin (n + 1)).castSucc) := by
            have h := hf (0 : Fin (n + 1)).castSucc
            rwa [Fin.val_castSucc, Fin.val_zero, List.getD_cons_zero] at h
          have h1 : Contains b (f (0 : Fin (n + 1)).succ) := by
            have h := hf (0 : Fin (n + 1)).succ
            rwa [Fin.val_succ, Fin.val_zero, zero_add, List.getD_cons_succ,
              List.getD_cons_zero] at h
          exact sub_sound h0 h1
        · intro k
          dsimp only [adjDiffList]
          rw [Fin.val_succ, List.getD_cons_succ]
          have htl_len : (b :: rest).length = n + 1 := by
            simp only [List.length_cons] at hl ⊢
            omega
          have htl_f : ∀ i : Fin (n + 1),
              Contains ((b :: rest).getD i.val (ofInt 0)) (f i.succ) := by
            intro i
            have h := hf i.succ
            rwa [Fin.val_succ, List.getD_cons_succ] at h
          have hrec := ih (b :: rest) (fun i => f i.succ) htl_len htl_f k
          have hcs : k.succ.castSucc = k.castSucc.succ :=
            Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ, Fin.val_succ, Fin.val_castSucc])
          rw [hcs]
          exact hrec

lemma adjDiffList_sound {n : ℕ} {l : List Interval} {f : Fin (n + 1) → ℝ}
    (hl : l.length = n + 1)
    (hf : ∀ i : Fin (n + 1), Contains (l.getD i.val (ofInt 0)) (f i)) :
    ∀ j : Fin n, Contains ((adjDiffList l).getD j.val (ofInt 0)) (f j.castSucc - f j.succ) :=
  adjDiffList_sound_aux n l f hl hf

def dotList : List Interval → List Interval → Interval
  | [], _ => { lo := 0, hi := 0 }
  | _, [] => { lo := 0, hi := 0 }
  | a :: as, b :: bs => add (mul a b) (dotList as bs)

private lemma dotList_sound_aux :
    ∀ (n : ℕ) (as bs : List Interval) (a b : Fin n → ℝ),
      as.length = n → bs.length = n →
      (∀ j : Fin n, Contains (as.getD j.val (ofInt 0)) (a j)) →
      (∀ j : Fin n, Contains (bs.getD j.val (ofInt 0)) (b j)) →
      Contains (dotList as bs) (∑ j : Fin n, a j * b j) := by
  intro n
  induction n with
  | zero =>
    intro as _ _ _ has _ _ _
    cases as with
    | cons _ _ =>
      simp only [List.length_cons] at has
      omega
    | nil =>
      dsimp only [dotList]
      rw [Fin.sum_univ_zero]
      constructor <;> simp only [Int.cast_zero, zero_div, le_refl]
  | succ n ih =>
    intro as bs a b has hbs ha hb
    cases as with
    | nil =>
      simp only [List.length_nil] at has
      omega
    | cons x xs =>
      cases bs with
      | nil =>
        simp only [List.length_nil] at hbs
        omega
      | cons y ys =>
        dsimp only [dotList]
        rw [Fin.sum_univ_succ]
        have hx : Contains x (a 0) := by
          have h := ha 0
          rwa [Fin.val_zero, List.getD_cons_zero] at h
        have hy : Contains y (b 0) := by
          have h := hb 0
          rwa [Fin.val_zero, List.getD_cons_zero] at h
        have hxs : xs.length = n := by
          simp only [List.length_cons] at has
          omega
        have hys : ys.length = n := by
          simp only [List.length_cons] at hbs
          omega
        have hta : ∀ j : Fin n, Contains (xs.getD j.val (ofInt 0)) (a j.succ) := by
          intro j
          have h := ha j.succ
          rwa [Fin.val_succ, List.getD_cons_succ] at h
        have htb : ∀ j : Fin n, Contains (ys.getD j.val (ofInt 0)) (b j.succ) := by
          intro j
          have h := hb j.succ
          rwa [Fin.val_succ, List.getD_cons_succ] at h
        exact add_sound (mul_sound hx hy)
          (ih xs ys (fun j => a j.succ) (fun j => b j.succ) hxs hys hta htb)

lemma dotList_sound {n : ℕ} {as bs : List Interval} {a b : Fin n → ℝ}
    (has : as.length = n) (hbs : bs.length = n)
    (ha : ∀ j : Fin n, Contains (as.getD j.val (ofInt 0)) (a j))
    (hb : ∀ j : Fin n, Contains (bs.getD j.val (ofInt 0)) (b j)) :
    Contains (dotList as bs) (∑ j : Fin n, a j * b j) :=
  dotList_sound_aux n as bs a b has hbs ha hb

def rSqQList : List ℚ :=
  List.ofFn (fun j : Fin M_grid => rGridQ j ^ 2)

lemma rSqQList_length : rSqQList.length = M_grid := by
  rw [rSqQList, List.length_ofFn]

lemma rSqQList_getD (j : Fin M_grid) : rSqQList.getD j.val 0 = rGridQ j ^ 2 := by
  rw [rSqQList, getD_ofFn]

def r2ExpSumList : List Interval → List ℚ → ℚ → Interval
  | [], _, _ => { lo := 0, hi := 0 }
  | _, [], _ => { lo := 0, hi := 0 }
  | bX :: bXs, rSq :: rSqs, hiQ =>
    let arg := hiQ * rSq / 2
    let term :=
      if 80 ≤ arg then mul bX { lo := 0, hi := 1 }
      else mul bX (expNegFast (ofRat arg))
    add term (r2ExpSumList bXs rSqs hiQ)

private lemma r2ExpSumList_sound_aux :
    ∀ (n : ℕ) (bXList : List Interval) (rSqList : List ℚ)
      (c : Fin n → ℝ) (rSq : Fin n → ℚ) (hiQ : ℚ),
      bXList.length = n → rSqList.length = n →
      0 ≤ hiQ →
      (∀ j : Fin n, 0 ≤ rSq j) →
      (∀ j : Fin n, Contains (bXList.getD j.val (ofInt 0)) (c j)) →
      (∀ j : Fin n, rSqList.getD j.val 0 = rSq j) →
      Contains (r2ExpSumList bXList rSqList hiQ)
        (∑ j : Fin n, c j * Real.exp (-(hiQ : ℝ) * (rSq j : ℝ) / 2)) := by
  intro n
  induction n with
  | zero =>
    intro bXList _ _ _ _ hbLen _ _ _ _ _
    cases bXList with
    | cons _ _ =>
      simp only [List.length_cons] at hbLen
      omega
    | nil =>
      dsimp only [r2ExpSumList]
      rw [Fin.sum_univ_zero]
      constructor <;> simp only [Int.cast_zero, zero_div, le_refl]
  | succ n ih =>
    intro bXList rSqList c rSq hiQ hbLen hrLen hhi hr_nn hc hr
    cases bXList with
    | nil =>
      simp only [List.length_nil] at hbLen
      omega
    | cons bX bXs =>
      cases rSqList with
      | nil =>
        simp only [List.length_nil] at hrLen
        omega
      | cons r rSqs =>
        dsimp only [r2ExpSumList]
        rw [Fin.sum_univ_succ]
        have hc0 : Contains bX (c 0) := by
          have h := hc 0
          rwa [Fin.val_zero, List.getD_cons_zero] at h
        have hr0_eq : r = rSq 0 := by
          have h := hr 0
          rwa [Fin.val_zero, List.getD_cons_zero] at h
        have hr0_nn : 0 ≤ r := by
          rw [hr0_eq]
          exact hr_nn 0
        let arg : ℚ := hiQ * r / 2
        have harg_nn : 0 ≤ arg := div_nonneg (mul_nonneg hhi hr0_nn) (by norm_num)
        have harg_cast : -((arg : ℚ) : ℝ) = -(hiQ : ℝ) * (rSq 0 : ℝ) / 2 := by
          rw [← hr0_eq]
          dsimp [arg]
          push_cast
          ring
        have hterm :
            Contains
              (if 80 ≤ arg then mul bX { lo := 0, hi := 1 }
               else mul bX (expNegFast (ofRat arg)))
              (c 0 * Real.exp (-(hiQ : ℝ) * (rSq 0 : ℝ) / 2)) := by
          rw [← harg_cast]
          by_cases h80 : 80 ≤ arg
          · simp only [h80, ↓reduceIte]
            have h80R : (80 : ℝ) ≤ (arg : ℝ) := by exact_mod_cast h80
            have hexp : Contains { lo := 0, hi := 1 } (Real.exp (-(arg : ℝ))) := by
              constructor
              · simpa only [Int.cast_zero, zero_div] using (Real.exp_pos _).le
              · simpa only [Int.cast_one] using exp_neg_large_le h80R
            exact mul_sound hc0 hexp
          · simp only [h80, ↓reduceIte]
            have hexp : Contains (expNegFast (ofRat arg)) (Real.exp (-(arg : ℝ))) :=
              expNegFast_sound (ofRat_lo_nonneg_of_nonneg harg_nn) (ofRat_sound arg)
            exact mul_sound hc0 hexp
        have hbXs : bXs.length = n := by
          simp only [List.length_cons] at hbLen
          omega
        have hrSqs : rSqs.length = n := by
          simp only [List.length_cons] at hrLen
          omega
        have hr_nn' : ∀ j : Fin n, 0 ≤ rSq j.succ := fun j => hr_nn j.succ
        have hc' : ∀ j : Fin n, Contains (bXs.getD j.val (ofInt 0)) (c j.succ) := by
          intro j
          have h := hc j.succ
          rwa [Fin.val_succ, List.getD_cons_succ] at h
        have hr' : ∀ j : Fin n, rSqs.getD j.val 0 = rSq j.succ := by
          intro j
          have h := hr j.succ
          rwa [Fin.val_succ, List.getD_cons_succ] at h
        exact add_sound hterm
          (ih bXs rSqs (fun j => c j.succ) (fun j => rSq j.succ) hiQ
            hbXs hrSqs hhi hr_nn' hc' hr')

lemma r2ExpSumList_sound {n : ℕ} {bXList : List Interval} {rSqList : List ℚ}
    {c : Fin n → ℝ} {rSq : Fin n → ℚ} {hiQ : ℚ}
    (hbLen : bXList.length = n) (hrLen : rSqList.length = n)
    (hhi : 0 ≤ hiQ)
    (hr_nonneg : ∀ j : Fin n, 0 ≤ rSq j)
    (hc : ∀ j : Fin n, Contains (bXList.getD j.val (ofInt 0)) (c j))
    (hr : ∀ j : Fin n, rSqList.getD j.val 0 = rSq j) :
    Contains (r2ExpSumList bXList rSqList hiQ)
      (∑ j : Fin n, c j * Real.exp (-(hiQ : ℝ) * (rSq j : ℝ) / 2)) :=
  r2ExpSumList_sound_aux n bXList rSqList c rSq hiQ hbLen hrLen hhi hr_nonneg hc hr

/-! ## 3. Region II Box Validator -/

def checkRegion2Box (bXList : List Interval) (jDeriv1Hi : ℤ) (loQ hiQ : ℚ) : Bool :=
  decide (0 < (ofRat loQ).lo) && decide (0 ≤ hiQ) &&
    decide (jDeriv1Hi ≤ (mul (sqrt (ofRat loQ)) (r2ExpSumList bXList rSqQList hiQ)).lo)

def checkRegion2List (bXList : List Interval) (jDeriv1Hi : ℤ) (boxes : List (ℚ × ℚ)) : Bool :=
  boxes.all (fun p => checkRegion2Box bXList jDeriv1Hi p.1 p.2)

lemma checkRegion2Box_sound {b : Fin M_grid → ℝ} {jD1 : Interval}
    {bXList : List Interval} {jDeriv1Hi : ℤ} {loQ hiQ : ℚ}
    (hcheck : checkRegion2Box bXList jDeriv1Hi loQ hiQ = true)
    (hjD1 : Contains jD1 (JDeriv b 1))
    (hjD1_hi : jD1.hi ≤ jDeriv1Hi)
    (hb : ∀ j, 0 ≤ b j)
    (hbLen : bXList.length = M_grid)
    (hbX : ∀ j : Fin M_grid,
      Contains (bXList.getD j.val (ofInt 0)) (b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)))) :
    0 < (loQ : ℝ) ∧ JDeriv b 1 ≤ JDerivBoxLower b (loQ : ℝ) (hiQ : ℝ) := by
  let _ := hb
  simp only [checkRegion2Box, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  obtain ⟨hlo_pos, hhi_nonneg, hbox_lo⟩ := hcheck
  have hloR_pos : 0 < (loQ : ℝ) := contains_pos_of_lo_pos hlo_pos (ofRat_sound loQ)
  have hsqrt_lo : Contains (sqrt (ofRat loQ)) (Real.sqrt (loQ : ℝ)) :=
    sqrt_sound hlo_pos.le (ofRat_sound loQ)
  have hr2Sum :
      Contains (r2ExpSumList bXList rSqQList hiQ)
        (∑ j : Fin M_grid,
          b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(hiQ : ℝ) * ((rGridQ j ^ 2 : ℚ) : ℝ) / 2)) :=
    r2ExpSumList_sound hbLen rSqQList_length hhi_nonneg
      (fun j => sq_nonneg (rGridQ j)) hbX rSqQList_getD
  have hsum_eq :
      (∑ j : Fin M_grid,
        b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(hiQ : ℝ) * ((rGridQ j ^ 2 : ℚ) : ℝ) / 2)) =
      (∑ j : Fin M_grid,
        b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(hiQ : ℝ) * (rGrid j) ^ 2 / 2)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [rGrid]
    push_cast
    rfl
  rw [hsum_eq] at hr2Sum
  have hbox :
      Contains (mul (sqrt (ofRat loQ)) (r2ExpSumList bXList rSqQList hiQ))
        (JDerivBoxLower b (loQ : ℝ) (hiQ : ℝ)) := by
    unfold JDerivBoxLower
    exact mul_sound hsqrt_lo hr2Sum
  exact ⟨hloR_pos, contains_le_of_hi_le_lo (hjD1_hi.trans hbox_lo) hjD1 hbox⟩

lemma checkRegion2List_sound {b : Fin M_grid → ℝ} {jD1 : Interval}
    {bXList : List Interval} {jDeriv1Hi : ℤ} {boxes : List (ℚ × ℚ)}
    (hcheck : checkRegion2List bXList jDeriv1Hi boxes = true)
    (hjD1 : Contains jD1 (JDeriv b 1))
    (hjD1_hi : jD1.hi ≤ jDeriv1Hi)
    (hb : ∀ j, 0 ≤ b j)
    (hbLen : bXList.length = M_grid)
    (hbX : ∀ j : Fin M_grid,
      Contains (bXList.getD j.val (ofInt 0)) (b j * (xGrid j.succ / Real.sqrt (2 * Real.pi)))) :
    ∀ p ∈ boxes, 0 < (p.1 : ℝ) ∧ JDeriv b 1 ≤ JDerivBoxLower b (p.1 : ℝ) (p.2 : ℝ) := by
  intro p hp
  simp only [checkRegion2List, List.all_eq_true] at hcheck
  exact checkRegion2Box_sound (hcheck p hp) hjD1 hjD1_hi hb hbLen hbX

end KomlosConjecture.Numeric.Cert.PsiIntervals

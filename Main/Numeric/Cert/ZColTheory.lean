import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Main.Numeric.Interval
import Main.Numeric.CertificateData
import Main.Init.PotentialsInit
import Main.Numeric.Cert.FastExp
import Main.Numeric.Cert.GridIntervals
import Main.Numeric.Cert.ZRecurrence
import Main.Numeric.Cert.ProfileConstruct
import Mathlib.Data.List.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Numeric.Cert.ZColTheory

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.CertificateData
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.FastExp
open KomlosConjecture.Numeric.Cert.GridIntervals
open KomlosConjecture.Numeric.Cert.ZRecurrence hiding checkIntervalSub
open KomlosConjecture.Numeric.Cert.ProfileConstruct

def checkIntervalSub (spec val : Interval) : Bool :=
  decide (spec.lo ≤ val.lo) && decide (val.hi ≤ spec.hi)

def checkPairSub (spec val : Interval × Interval) : Bool :=
  checkIntervalSub spec.1 val.1 && checkIntervalSub spec.2 val.2

def checkIntervalListSub : List Interval → List Interval → Bool
  | [], [] => true
  | s :: ss, v :: vs => checkIntervalSub s v && checkIntervalListSub ss vs
  | _, _ => false

lemma checkIntervalSub_sound {spec val : Interval} {x : ℝ}
    (hval : Contains val x) (hsub : checkIntervalSub spec val = true) :
    Contains spec x := by
  unfold checkIntervalSub at hsub
  rw [Bool.and_eq_true] at hsub
  exact contains_of_le_of_le (of_decide_eq_true hsub.1) (of_decide_eq_true hsub.2) hval

lemma checkPairSub_sound {spec val : Interval × Interval} {x y : ℝ}
    (hx : Contains val.1 x) (hy : Contains val.2 y) (hsub : checkPairSub spec val = true) :
    Contains spec.1 x ∧ Contains spec.2 y := by
  unfold checkPairSub at hsub
  rw [Bool.and_eq_true] at hsub
  exact ⟨checkIntervalSub_sound hx hsub.1, checkIntervalSub_sound hy hsub.2⟩

lemma checkIntervalListSub_sound {specs vals : List Interval}
    (hsub : checkIntervalListSub specs vals = true) :
    specs.length = vals.length ∧
      ∀ i < specs.length, checkIntervalSub (specs.getD i (ofInt 0)) (vals.getD i (ofInt 0)) = true := by
  induction specs generalizing vals with
  | nil =>
    cases vals with
    | nil => simp
    | cons _ _ => simp [checkIntervalListSub] at hsub
  | cons s ss ih =>
    cases vals with
    | nil => simp [checkIntervalListSub] at hsub
    | cons v vs =>
      dsimp only [checkIntervalListSub] at hsub
      rw [Bool.and_eq_true] at hsub
      have hrec := ih hsub.2
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons, hrec.1]
      · intro i hi
        cases i with
        | zero =>
          rw [List.getD_cons_zero, List.getD_cons_zero]
          exact hsub.1
        | succ k =>
          rw [List.getD_cons_succ, List.getD_cons_succ]
          exact hrec.2 k (by simp only [List.length_cons] at hi; omega)

lemma mul_lo_nonneg_of_lo_nonneg {I J : Interval}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hIle : I.lo ≤ I.hi) (hJle : J.lo ≤ J.hi) :
    0 ≤ (mul I J).lo := by
  have hIhi : 0 ≤ I.hi := hI.trans hIle
  have hJhi : 0 ≤ J.hi := hJ.trans hJle
  have hp1 : 0 ≤ I.lo * J.lo := mul_nonneg hI hJ
  have hp2 : 0 ≤ I.lo * J.hi := mul_nonneg hI hJhi
  have hp3 : 0 ≤ I.hi * J.lo := mul_nonneg hIhi hJ
  have hp4 : 0 ≤ I.hi * J.hi := mul_nonneg hIhi hJhi
  have hpmin : 0 ≤ min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) :=
    le_min (le_min hp1 hp2) (le_min hp3 hp4)
  dsimp [mul, floorDiv]
  exact Int.ediv_nonneg hpmin Q_den_pos_int.le

section Helpers

private lemma zeroInterval_sound : Contains { lo := 0, hi := 0 } 0 := by
  constructor
  · change ((0 : ℤ) : ℝ) / (Q_den : ℝ) ≤ 0
    rw [Int.cast_zero, zero_div]
  · change 0 ≤ ((0 : ℤ) : ℝ) / (Q_den : ℝ)
    rw [Int.cast_zero, zero_div]

private lemma interval_lo_le_hi_of_contains {I : Interval} {x : ℝ} (hx : Contains I x) :
    I.lo ≤ I.hi := by
  have hlo : (I.lo : ℝ) ≤ x * (Q_den : ℝ) := (div_le_iff₀ Q_den_pos).mp hx.1
  have hhi : x * (Q_den : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ Q_den_pos).mp hx.2
  exact Int.cast_le.mp (hlo.trans hhi)

private lemma getD_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private lemma duIntList_lo_nonneg (i : Fin N_grid) :
    0 ≤ (duIntList.getD i.val (ofInt 0)).lo := by
  rw [duIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (uGridQ_succ_sub_pos i).le

private lemma map_getD_of_lt {α β : Type*} (f : α → β) (l : List α) (d₁ : α) (d₂ : β)
    {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d₂ = f (l.getD k d₁) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => rw [List.map_cons, List.getD_cons_zero, List.getD_cons_zero]
    | succ m =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simp only [List.length_cons] at hk; omega)

private lemma len_cons10 {α : Type*}
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α) (l : List α) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: l).length = l.length + 10 := by
  simp only [List.length_cons]

private lemma qRows_length : qRows.length = N_grid := by
  dsimp only [qRows, N_grid]
  repeat rw [len_cons10]
  rw [List.length_nil]

private lemma sum_fin_eq_sum_range_dite (f : Fin N_grid → ℝ) :
    ∑ idx : Fin N_grid, f idx =
      ∑ i ∈ Finset.range N_grid, (if hi : i < N_grid then f ⟨i, hi⟩ else 0) := by
  have h1 :
      ∑ idx : Fin N_grid, f idx =
        ∑ idx : Fin N_grid, (if hi : (idx : ℕ) < N_grid then f ⟨idx, hi⟩ else 0) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [dite_eq_left idx.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range
    (fun i => if hi : i < N_grid then f ⟨i, hi⟩ else 0) N_grid]

private lemma ZFun_last (P : ProfileData) (u : ℝ) :
    ZFun P ⟨M_grid, by decide⟩ u = EFun u := by
  unfold ZFun EFun
  rw [HFun_last P u, add_zero]

end Helpers

def computeSpeedList : List Interval :=
  qRows.map (fun r => speedRowInterval r dxIntList)

def eListAux (eCurr : Interval) : List Interval → List Interval
  | [] => [eCurr]
  | duI :: dus => eCurr :: eListAux (mul eCurr (expNegFast duI)) dus

def eListFrom (dus : List Interval) : List Interval :=
  eListAux (ofInt 1) dus

def A0FromLists : List Interval → List Interval → Interval
  | spI :: sps, ePrev :: eNext :: es => add (mul spI (sub ePrev eNext)) (A0FromLists sps (eNext :: es))
  | _, _ => { lo := 0, hi := 0 }

def B0FromLists : List Interval → List Interval → Interval
  | LI :: Ls, ePrev :: eNext :: es => add (mul LI (sub ePrev eNext)) (B0FromLists Ls (eNext :: es))
  | _, _ => { lo := 0, hi := 0 }

lemma computeSpeedList_length : computeSpeedList.length = N_grid := by
  rw [computeSpeedList, List.length_map, qRows_length]

lemma computeSpeedList_sound (i : Fin N_grid) :
    Contains (computeSpeedList.getD i.val (ofInt 0)) (h160ProfileData.speedVal i) := by
  have hget :
      computeSpeedList.getD i.val (ofInt 0) = speedRowInterval (qRows.getD i.val []) dxIntList := by
    rw [computeSpeedList]
    exact map_getD_of_lt (fun r => speedRowInterval r dxIntList) qRows [] (ofInt 0)
      (by rw [qRows_length]; exact i.isLt)
  rw [hget]
  have hrow := h160_row_sound i
  exact speedRowInterval_sound hrow.1 hrow.2.1

private lemma eListAux_length (eCurr : Interval) (dus : List Interval) :
    (eListAux eCurr dus).length = dus.length + 1 := by
  induction dus generalizing eCurr with
  | nil => rfl
  | cons duI dus ih =>
    simp only [eListAux, List.length_cons, ih]

lemma eListFrom_du_length : (eListFrom duIntList).length = N_grid + 1 := by
  rw [eListFrom, eListAux_length, duIntList_length]

private lemma EFun_step (i : Fin N_grid) :
    EFun (uGrid i.succ) =
      EFun (uGrid i.castSucc) * Real.exp (-(uGrid i.succ - uGrid i.castSucc)) := by
  unfold EFun
  rw [← Real.exp_add]
  congr 1
  ring

private lemma eListAux_sound (start : ℕ) (dus : List Interval)
    (hlen : start + dus.length = N_grid)
    (eCurr : Interval) (heCurr : Contains eCurr (EFun (uGrid ⟨start, by omega⟩)))
    (hdus : ∀ k (hk : k < dus.length),
      Contains (dus.getD k (ofInt 0))
        (uGrid (⟨start + k, by omega⟩ : Fin N_grid).succ -
         uGrid (⟨start + k, by omega⟩ : Fin N_grid).castSucc))
    (hdus_lo : ∀ k < dus.length, 0 ≤ (dus.getD k (ofInt 0)).lo) :
    ∀ k (hk : k ≤ dus.length),
      Contains ((eListAux eCurr dus).getD k (ofInt 0)) (EFun (uGrid ⟨start + k, by omega⟩)) := by
  induction dus generalizing start eCurr with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp only [List.length_nil] at hk; omega
    subst hk0
    dsimp only [eListAux]
    rw [List.getD_cons_zero]
    exact heCurr
  | cons duI dus' ih =>
    intro k hk
    cases k with
    | zero =>
      dsimp only [eListAux]
      rw [List.getD_cons_zero]
      exact heCurr
    | succ m =>
      dsimp only [eListAux]
      rw [List.getD_cons_succ]
      have hlen' : (start + 1) + dus'.length = N_grid := by
        simp only [List.length_cons] at hlen; omega
      have hstart_lt : start < N_grid := by
        simp only [List.length_cons] at hlen; omega
      let idx : Fin N_grid := ⟨start, hstart_lt⟩
      have hdu0 : Contains duI (uGrid idx.succ - uGrid idx.castSucc) := by
        have h := hdus 0 (by simp)
        rw [List.getD_cons_zero] at h
        have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx := Fin.ext (Nat.add_zero start)
        rwa [hidx] at h
      have hdu0_lo : 0 ≤ duI.lo := by
        have h := hdus_lo 0 (by simp)
        rwa [List.getD_cons_zero] at h
      have hexp :
          Contains (expNegFast duI) (Real.exp (-(uGrid idx.succ - uGrid idx.castSucc))) :=
        expNegFast_sound hdu0_lo hdu0
      have hmul :
          Contains (mul eCurr (expNegFast duI))
            (EFun (uGrid idx.castSucc) * Real.exp (-(uGrid idx.succ - uGrid idx.castSucc))) :=
        mul_sound heCurr hexp
      have heNext :
          Contains (mul eCurr (expNegFast duI)) (EFun (uGrid ⟨start + 1, by omega⟩)) := by
        have hsucc_eq : idx.succ = (⟨start + 1, by omega⟩ : Fin (N_grid + 1)) := Fin.ext rfl
        rw [← hsucc_eq, EFun_step idx]
        exact hmul
      have hdus' : ∀ r (hr : r < dus'.length),
          Contains (dus'.getD r (ofInt 0))
            (uGrid (⟨start + 1 + r, by omega⟩ : Fin N_grid).succ -
             uGrid (⟨start + 1 + r, by omega⟩ : Fin N_grid).castSucc) := by
        intro r hr
        have h := hdus (r + 1) (by simp only [List.length_cons]; omega)
        rw [List.getD_cons_succ] at h
        have hidx : (⟨start + (r + 1), by omega⟩ : Fin N_grid) = ⟨start + 1 + r, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rwa [hidx] at h
      have hdus'_lo : ∀ r < dus'.length, 0 ≤ (dus'.getD r (ofInt 0)).lo := by
        intro r hr
        have h := hdus_lo (r + 1) (by simp only [List.length_cons]; omega)
        rwa [List.getD_cons_succ] at h
      have hm : m ≤ dus'.length := by simp only [List.length_cons] at hk; omega
      have hrec := ih (start + 1) hlen' (mul eCurr (expNegFast duI)) heNext hdus' hdus'_lo m hm
      have hfin : (⟨start + 1 + m, by omega⟩ : Fin (N_grid + 1)) = ⟨start + (m + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [hfin] at hrec

lemma eListFrom_du_sound (i : Fin (N_grid + 1)) :
    Contains ((eListFrom duIntList).getD i.val (ofInt 0)) (EFun (uGrid i)) := by
  have h0 : Contains (ofInt 1) (EFun (uGrid ⟨0, Nat.succ_pos N_grid⟩)) := by
    have hidx : (⟨0, Nat.succ_pos N_grid⟩ : Fin (N_grid + 1)) = 0 := Fin.ext rfl
    rw [hidx, uGrid_zero]
    unfold EFun
    rw [neg_zero, Real.exp_zero]
    simpa only [Int.cast_one] using ofInt_sound 1
  have hdus : ∀ k (hk : k < duIntList.length),
      Contains (duIntList.getD k (ofInt 0))
        (uGrid (⟨0 + k, by rw [duIntList_length] at hk; omega⟩ : Fin N_grid).succ -
         uGrid (⟨0 + k, by rw [duIntList_length] at hk; omega⟩ : Fin N_grid).castSucc) := by
    intro k hk
    rw [duIntList_length] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact duIntList_sound ⟨k, hk⟩
  have hdus_lo : ∀ k < duIntList.length, 0 ≤ (duIntList.getD k (ofInt 0)).lo := by
    intro k hk
    rw [duIntList_length] at hk
    exact duIntList_lo_nonneg ⟨k, hk⟩
  have hres := eListAux_sound 0 duIntList (by rw [duIntList_length]; omega)
    (ofInt 1) h0 hdus hdus_lo i.val (by rw [duIntList_length]; exact Nat.le_of_lt_succ i.isLt)
  have hfin : (⟨0 + i.val, by omega⟩ : Fin (N_grid + 1)) = i := Fin.ext (Nat.zero_add i.val)
  rwa [hfin] at hres

private lemma B0FromLists_eq_A0FromLists (xs es : List Interval) :
    B0FromLists xs es = A0FromLists xs es := by
  induction xs generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons _ _ => rfl
  | cons x xs ih =>
    cases es with
    | nil => rfl
    | cons e1 es1 =>
      cases es1 with
      | nil => rfl
      | cons e2 es2 =>
        dsimp only [B0FromLists, A0FromLists]
        rw [ih (e2 :: es2)]

private lemma A0FromLists_sound_gen (start : ℕ) (xs es : List Interval)
    (hxLen : start + xs.length = N_grid) (heLen : es.length = xs.length + 1)
    (f : Fin N_grid → ℝ)
    (hxs : ∀ k (hk : k < xs.length),
      Contains (xs.getD k (ofInt 0)) (f ⟨start + k, by omega⟩))
    (he : ∀ k (hk : k ≤ xs.length),
      Contains (es.getD k (ofInt 0)) (EFun (uGrid ⟨start + k, by omega⟩))) :
    Contains (A0FromLists xs es)
      (∑ k ∈ Finset.range xs.length,
        if hk : start + k < N_grid then
          f ⟨start + k, hk⟩ *
            (Real.exp (-uGrid (⟨start + k, hk⟩ : Fin N_grid).castSucc) -
             Real.exp (-uGrid (⟨start + k, hk⟩ : Fin N_grid).succ))
        else 0) := by
  induction xs generalizing start es with
  | nil =>
    cases es with
    | nil => simp only [List.length_nil] at heLen; omega
    | cons e0 rest =>
      cases rest with
      | nil =>
        dsimp only [A0FromLists]
        simp only [List.length_nil, Finset.range_zero, Finset.sum_empty]
        exact zeroInterval_sound
      | cons _ _ => simp only [List.length_nil, List.length_cons] at heLen; omega
  | cons x xs' ih =>
    cases es with
    | nil => simp only [List.length_nil, List.length_cons] at heLen; omega
    | cons ePrev rest =>
      cases rest with
      | nil => simp only [List.length_nil, List.length_cons] at heLen; omega
      | cons eNext es' =>
        dsimp only [A0FromLists]
        have hstart_lt : start < N_grid := by
          simp only [List.length_cons] at hxLen; omega
        let idx : Fin N_grid := ⟨start, hstart_lt⟩
        have hx0 : Contains x (f idx) := by
          have h := hxs 0 (by simp)
          rw [List.getD_cons_zero] at h
          have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx := Fin.ext (Nat.add_zero start)
          rwa [hidx] at h
        have he0 : Contains ePrev (Real.exp (-uGrid idx.castSucc)) := by
          have h := he 0 (by simp)
          rw [List.getD_cons_zero] at h
          have hidx : (⟨start + 0, by omega⟩ : Fin (N_grid + 1)) = idx.castSucc :=
            Fin.ext (Nat.add_zero start)
          rwa [hidx] at h
        have he1 : Contains eNext (Real.exp (-uGrid idx.succ)) := by
          have h := he 1 (by simp)
          rw [List.getD_cons_succ, List.getD_cons_zero] at h
          have hidx : (⟨start + 1, by omega⟩ : Fin (N_grid + 1)) = idx.succ := Fin.ext rfl
          rwa [hidx] at h
        have hhead :
            Contains (mul x (sub ePrev eNext))
              (f idx * (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ))) :=
          mul_sound hx0 (sub_sound he0 he1)
        have hxLen' : (start + 1) + xs'.length = N_grid := by
          simp only [List.length_cons] at hxLen; omega
        have heLen' : (eNext :: es').length = xs'.length + 1 := by
          simp only [List.length_cons] at heLen ⊢; omega
        have hxs' : ∀ k (hk : k < xs'.length),
            Contains (xs'.getD k (ofInt 0)) (f ⟨(start + 1) + k, by omega⟩) := by
          intro k hk
          have h := hxs (k + 1) (by simp only [List.length_cons]; omega)
          rw [List.getD_cons_succ] at h
          have hidx : (⟨start + (k + 1), by omega⟩ : Fin N_grid) = ⟨(start + 1) + k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at h
        have he' : ∀ k (hk : k ≤ xs'.length),
            Contains ((eNext :: es').getD k (ofInt 0))
              (EFun (uGrid ⟨(start + 1) + k, by omega⟩)) := by
          intro k hk
          have h := he (k + 1) (by simp only [List.length_cons]; omega)
          rw [List.getD_cons_succ] at h
          have hidx :
              (⟨start + (k + 1), by omega⟩ : Fin (N_grid + 1)) = ⟨(start + 1) + k, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [hidx] at h
        have htail := ih (start + 1) (eNext :: es') hxLen' heLen' hxs' he'
        have hcomb := add_sound hhead htail
        have hsum :
            f idx * (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ)) +
              (∑ k ∈ Finset.range xs'.length,
                if hk : (start + 1) + k < N_grid then
                  f ⟨(start + 1) + k, hk⟩ *
                    (Real.exp (-uGrid (⟨(start + 1) + k, hk⟩ : Fin N_grid).castSucc) -
                     Real.exp (-uGrid (⟨(start + 1) + k, hk⟩ : Fin N_grid).succ))
                else 0) =
            ∑ k ∈ Finset.range (x :: xs').length,
              if hk : start + k < N_grid then
                f ⟨start + k, hk⟩ *
                  (Real.exp (-uGrid (⟨start + k, hk⟩ : Fin N_grid).castSucc) -
                   Real.exp (-uGrid (⟨start + k, hk⟩ : Fin N_grid).succ))
              else 0 := by
          rw [List.length_cons, Finset.sum_range_succ', add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            have hk1 : (start + 1) + k < N_grid := by omega
            have hk2 : start + (k + 1) < N_grid := by omega
            rw [dite_eq_left hk1, dite_eq_left hk2]
            have hidxk : (⟨(start + 1) + k, hk1⟩ : Fin N_grid) = ⟨start + (k + 1), hk2⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidxk]
          · rw [dite_eq_left (by omega : start + 0 < N_grid)]
            have hidx0 : (⟨start + 0, by omega⟩ : Fin N_grid) = idx := Fin.ext (Nat.add_zero start)
            rw [hidx0]
        rwa [hsum] at hcomb

lemma A0FromLists_sound {sps es : List Interval}
    (hsLen : sps.length = N_grid) (heLen : es.length = N_grid + 1)
    (hs : ∀ i : Fin N_grid, Contains (sps.getD i.val (ofInt 0)) (h160ProfileData.speedVal i))
    (he : ∀ i : Fin (N_grid + 1), Contains (es.getD i.val (ofInt 0)) (EFun (uGrid i))) :
    Contains (A0FromLists sps es) (A0Val h160ProfileData) := by
  have hs' : ∀ k (hk : k < sps.length),
      Contains (sps.getD k (ofInt 0)) (h160ProfileData.speedVal ⟨0 + k, by omega⟩) := by
    intro k hk
    rw [hsLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact hs ⟨k, hk⟩
  have he' : ∀ k (hk : k ≤ sps.length),
      Contains (es.getD k (ofInt 0)) (EFun (uGrid ⟨0 + k, by omega⟩)) := by
    intro k hk
    rw [hsLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin (N_grid + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ :=
      Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact he ⟨k, Nat.lt_succ_of_le hk⟩
  have hres := A0FromLists_sound_gen 0 sps es (by rw [hsLen]; omega) (by rw [hsLen, heLen])
    h160ProfileData.speedVal hs' he'
  have hsum :
      A0Val h160ProfileData =
        ∑ k ∈ Finset.range sps.length,
          if hk : 0 + k < N_grid then
            h160ProfileData.speedVal ⟨0 + k, hk⟩ *
              (Real.exp (-uGrid (⟨0 + k, hk⟩ : Fin N_grid).castSucc) -
               Real.exp (-uGrid (⟨0 + k, hk⟩ : Fin N_grid).succ))
          else 0 := by
    rw [hsLen]
    unfold A0Val
    rw [sum_fin_eq_sum_range_dite]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk0 : 0 + k < N_grid := by omega
    rw [dite_eq_left hk, dite_eq_left hk0]
    have hidx : (⟨k, hk⟩ : Fin N_grid) = ⟨0 + k, hk0⟩ := Fin.ext (Nat.zero_add k).symm
    rw [hidx]
  rwa [hsum]

lemma B0FromLists_sound {sps_L es : List Interval}
    (hLLen : sps_L.length = N_grid) (heLen : es.length = N_grid + 1)
    (hL : ∀ i : Fin N_grid, Contains (sps_L.getD i.val (ofInt 0)) (h160ProfileData.LVal i))
    (he : ∀ i : Fin (N_grid + 1), Contains (es.getD i.val (ofInt 0)) (EFun (uGrid i))) :
    Contains (B0FromLists sps_L es) (B0Val h160ProfileData) := by
  rw [B0FromLists_eq_A0FromLists]
  have hL' : ∀ k (hk : k < sps_L.length),
      Contains (sps_L.getD k (ofInt 0)) (h160ProfileData.LVal ⟨0 + k, by omega⟩) := by
    intro k hk
    rw [hLLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact hL ⟨k, hk⟩
  have he' : ∀ k (hk : k ≤ sps_L.length),
      Contains (es.getD k (ofInt 0)) (EFun (uGrid ⟨0 + k, by omega⟩)) := by
    intro k hk
    rw [hLLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin (N_grid + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ :=
      Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact he ⟨k, Nat.lt_succ_of_le hk⟩
  have hres := A0FromLists_sound_gen 0 sps_L es (by rw [hLLen]; omega) (by rw [hLLen, heLen])
    h160ProfileData.LVal hL' he'
  have hsum :
      B0Val h160ProfileData =
        ∑ k ∈ Finset.range sps_L.length,
          if hk : 0 + k < N_grid then
            h160ProfileData.LVal ⟨0 + k, hk⟩ *
              (Real.exp (-uGrid (⟨0 + k, hk⟩ : Fin N_grid).castSucc) -
               Real.exp (-uGrid (⟨0 + k, hk⟩ : Fin N_grid).succ))
          else 0 := by
    rw [hLLen]
    unfold B0Val
    rw [sum_fin_eq_sum_range_dite]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hk0 : 0 + k < N_grid := by omega
    rw [dite_eq_left hk, dite_eq_left hk0]
    have hidx : (⟨k, hk⟩ : Fin N_grid) = ⟨0 + k, hk0⟩ := Fin.ext (Nat.zero_add k).symm
    rw [hidx]
  rwa [hsum]

def evalColAux :
    List ℕ → List Interval → List Interval → List Interval → List Interval →
      Interval → Interval → Interval → Interval × Interval
  | q :: qs, duI :: dus, spI :: sps, LI :: Ls, ePrev :: eNext :: es, zCurr, betaAcc, gammaAcc =>
    let oneSub := oneSubHInterval q
    let zNext := mul zCurr (expNegFast (mul oneSub duI))
    let dE := sub ePrev eNext
    let LNext := Ls.headD { lo := 0, hi := 0 }
    let dI := sub LI LNext
    let beta' := add betaAcc (mul spI (sub (divPos (sub zCurr zNext) oneSub) dE))
    let gamma' := add gammaAcc (mul dI (sub zNext eNext))
    evalColAux qs dus sps Ls (eNext :: es) zNext beta' gamma'
  | _, _, _, _, _, _, betaAcc, gammaAcc => (betaAcc, gammaAcc)

def evalCol (j : ℕ) (sps es : List Interval) : Interval × Interval :=
  evalColAux (qRows.map (fun r => r.getD j 0)) duIntList sps LIntList es
    (ofInt 1) { lo := 0, hi := 0 } { lo := 0, hi := 0 }

private lemma evalColAux_sound (j : Fin M_grid) (start : ℕ)
    (qs : List ℕ) (dus sps Ls es : List Interval)
    (zCurr betaAcc gammaAcc : Interval)
    (hlen : start + qs.length = N_grid)
    (hdusLen : dus.length = qs.length)
    (hspsLen : sps.length = qs.length)
    (hLsLen : Ls.length = qs.length)
    (hesLen : es.length = qs.length + 1)
    (hqs : ∀ k (hk : k < qs.length),
      h160ProfileData.hExt ⟨start + k, by omega⟩ j.castSucc = (qs.getD k 0 : ℝ) / 10000000 ∧
      5 * qs.getD k 0 ≤ 4 * 10000000)
    (hdus : ∀ k (hk : k < dus.length),
      Contains (dus.getD k (ofInt 0))
        (uGrid (⟨start + k, by omega⟩ : Fin N_grid).succ -
         uGrid (⟨start + k, by omega⟩ : Fin N_grid).castSucc))
    (hdus_lo : ∀ k < dus.length, 0 ≤ (dus.getD k (ofInt 0)).lo)
    (hsps : ∀ k (hk : k < sps.length),
      Contains (sps.getD k (ofInt 0)) (h160ProfileData.speedVal ⟨start + k, by omega⟩))
    (hLs : ∀ k (hk : k < Ls.length),
      Contains (Ls.getD k (ofInt 0)) (h160ProfileData.LVal ⟨start + k, by omega⟩))
    (hes : ∀ k (hk : k ≤ qs.length),
      Contains (es.getD k (ofInt 0)) (EFun (uGrid ⟨start + k, by omega⟩)))
    (hzCurr : Contains zCurr (ZFun h160ProfileData j.castSucc (uGrid ⟨start, by omega⟩)))
    (hbeta : Contains betaAcc
      (∑ i ∈ Finset.range start,
        if hi : i < N_grid then
          h160ProfileData.speedVal ⟨i, hi⟩ *
            ((ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
              (1 - h160ProfileData.hExt ⟨i, hi⟩ j.castSucc) -
              (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
        else 0))
    (hgamma : Contains gammaAcc
      (∑ i ∈ Finset.range start,
        if hi : i < N_grid then
          h160ProfileData.dVal ⟨i, hi⟩ *
            (ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
              EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
        else 0)) :
    Contains (evalColAux qs dus sps Ls es zCurr betaAcc gammaAcc).1
      (betaVal h160ProfileData j.castSucc) ∧
    Contains (evalColAux qs dus sps Ls es zCurr betaAcc gammaAcc).2
      (gammaVal h160ProfileData j.castSucc) := by
  induction qs generalizing start dus sps Ls es zCurr betaAcc gammaAcc with
  | nil =>
    dsimp only [evalColAux]
    have hstart : start = N_grid := by simp only [List.length_nil] at hlen; omega
    rw [hstart] at hbeta hgamma
    refine ⟨?_, ?_⟩
    · have hsum :
          betaVal h160ProfileData j.castSucc =
            ∑ i ∈ Finset.range N_grid,
              if hi : i < N_grid then
                h160ProfileData.speedVal ⟨i, hi⟩ *
                  ((ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                      ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
                    (1 - h160ProfileData.hExt ⟨i, hi⟩ j.castSucc) -
                    (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                      Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
              else 0 := by
        unfold betaVal
        exact sum_fin_eq_sum_range_dite fun idx =>
          h160ProfileData.speedVal idx *
            ((ZFun h160ProfileData j.castSucc (uGrid idx.castSucc) -
                ZFun h160ProfileData j.castSucc (uGrid idx.succ)) /
              (1 - h160ProfileData.hExt idx j.castSucc) -
              (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ)))
      rwa [hsum]
    · have hsum :
          gammaVal h160ProfileData j.castSucc =
            ∑ i ∈ Finset.range N_grid,
              if hi : i < N_grid then
                h160ProfileData.dVal ⟨i, hi⟩ *
                  (ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
                    EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
              else 0 := by
        unfold gammaVal
        exact sum_fin_eq_sum_range_dite fun idx =>
          h160ProfileData.dVal idx *
            (ZFun h160ProfileData j.castSucc (uGrid idx.succ) - EFun (uGrid idx.succ))
      rwa [hsum]
  | cons q qs' ih =>
    cases dus with
    | nil => simp only [List.length_nil, List.length_cons] at hdusLen; omega
    | cons duI dus' =>
      cases sps with
      | nil => simp only [List.length_nil, List.length_cons] at hspsLen; omega
      | cons spI sps' =>
        cases Ls with
        | nil => simp only [List.length_nil, List.length_cons] at hLsLen; omega
        | cons LI Ls' =>
          cases es with
          | nil => simp only [List.length_nil, List.length_cons] at hesLen; omega
          | cons ePrev rest =>
            cases rest with
            | nil => simp only [List.length_nil, List.length_cons] at hesLen; omega
            | cons eNext es' =>
              dsimp only [evalColAux]
              let oneSub := oneSubHInterval q
              let zNext := mul zCurr (expNegFast (mul oneSub duI))
              let dE := sub ePrev eNext
              let LNext := Ls'.headD { lo := 0, hi := 0 }
              let dI := sub LI LNext
              let beta' := add betaAcc (mul spI (sub (divPos (sub zCurr zNext) oneSub) dE))
              let gamma' := add gammaAcc (mul dI (sub zNext eNext))
              have hstart_lt : start < N_grid := by
                simp only [List.length_cons] at hlen; omega
              let idx : Fin N_grid := ⟨start, hstart_lt⟩
              have hq0 :
                  h160ProfileData.hExt idx j.castSucc = (q : ℝ) / 10000000 ∧
                  5 * q ≤ 4 * 10000000 := by
                have h := hqs 0 (by simp)
                rw [List.getD_cons_zero] at h
                have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx :=
                  Fin.ext (Nat.add_zero start)
                rwa [hidx] at h
              have honeSub_sound :
                  Contains oneSub (1 - h160ProfileData.hExt idx j.castSucc) := by
                rw [hq0.1]
                exact oneSubHInterval_sound q
              have honeSub_pos : 0 < oneSub.lo := oneSubHInterval_lo_pos hq0.2
              have hdu0 : Contains duI (uGrid idx.succ - uGrid idx.castSucc) := by
                have h := hdus 0 (by simp)
                rw [List.getD_cons_zero] at h
                have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx :=
                  Fin.ext (Nat.add_zero start)
                rwa [hidx] at h
              have hdu0_lo : 0 ≤ duI.lo := by
                have h := hdus_lo 0 (by simp)
                rwa [List.getD_cons_zero] at h
              have harg_lo : 0 ≤ (mul oneSub duI).lo :=
                mul_lo_nonneg_of_lo_nonneg honeSub_pos.le hdu0_lo le_rfl
                  (interval_lo_le_hi_of_contains hdu0)
              have harg_sound :
                  Contains (mul oneSub duI)
                    ((1 - h160ProfileData.hExt idx j.castSucc) * (uGrid idx.succ - uGrid idx.castSucc)) :=
                mul_sound honeSub_sound hdu0
              have hexp_sound :
                  Contains (expNegFast (mul oneSub duI))
                    (Real.exp (-(1 - h160ProfileData.hExt idx j.castSucc) *
                      (uGrid idx.succ - uGrid idx.castSucc))) := by
                have h := expNegFast_sound harg_lo harg_sound
                rwa [← neg_mul] at h
              have hzCurr' :
                  Contains zCurr (ZFun h160ProfileData j.castSucc (uGrid idx.castSucc)) := hzCurr
              have hzNext_succ :
                  Contains zNext (ZFun h160ProfileData j.castSucc (uGrid idx.succ)) := by
                have h := mul_sound hzCurr' hexp_sound
                rwa [← ZFun_step h160ProfileData idx j.castSucc] at h
              have hzNext :
                  Contains zNext (ZFun h160ProfileData j.castSucc (uGrid ⟨start + 1, by omega⟩)) := by
                have hsucc_eq : idx.succ = (⟨start + 1, by omega⟩ : Fin (N_grid + 1)) := Fin.ext rfl
                have h := hzNext_succ
                rwa [hsucc_eq] at h
              have hePrev : Contains ePrev (EFun (uGrid idx.castSucc)) := by
                have h := hes 0 (by simp)
                rw [List.getD_cons_zero] at h
                have hidx : (⟨start + 0, by omega⟩ : Fin (N_grid + 1)) = idx.castSucc :=
                  Fin.ext (Nat.add_zero start)
                rwa [hidx] at h
              have heNext : Contains eNext (EFun (uGrid idx.succ)) := by
                have h := hes 1 (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ, List.getD_cons_zero] at h
                have hidx : (⟨start + 1, by omega⟩ : Fin (N_grid + 1)) = idx.succ := Fin.ext rfl
                rwa [hidx] at h
              have hdE :
                  Contains dE (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ)) :=
                sub_sound hePrev heNext
              have hspI : Contains spI (h160ProfileData.speedVal idx) := by
                have h := hsps 0 (by simp)
                rw [List.getD_cons_zero] at h
                have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx :=
                  Fin.ext (Nat.add_zero start)
                rwa [hidx] at h
              have hL0 : Contains LI (h160ProfileData.LVal idx) := by
                have h := hLs 0 (by simp)
                rw [List.getD_cons_zero] at h
                have hidx : (⟨start + 0, by omega⟩ : Fin N_grid) = idx :=
                  Fin.ext (Nat.add_zero start)
                rwa [hidx] at h
              have hLNext :
                  Contains LNext
                    ((Fin.snoc h160ProfileData.LVal 0 : Fin (N_grid + 1) → ℝ) idx.succ) := by
                dsimp only [LNext]
                cases hLs'_eq : Ls' with
                | nil =>
                  dsimp only [List.headD]
                  have hqs'0 : qs'.length = 0 := by
                    rw [hLs'_eq] at hLsLen
                    simp only [List.length_cons, List.length_nil] at hLsLen
                    omega
                  have hlast_val : start + 1 = N_grid := by
                    simp only [List.length_cons, hqs'0] at hlen; omega
                  have hlast : idx.succ = Fin.last N_grid := by
                    rw [Fin.ext_iff, Fin.val_last]
                    exact hlast_val
                  rw [hlast, Fin.snoc_last]
                  exact zeroInterval_sound
                | cons L1 Ls'' =>
                  dsimp only [List.headD]
                  have h1lt : 1 < (LI :: Ls').length := by rw [hLs'_eq]; simp
                  have h := hLs 1 h1lt
                  have hgetL1 : Ls'.getD 0 (ofInt 0) = L1 := by
                    rw [hLs'_eq, List.getD_cons_zero]
                  rw [List.getD_cons_succ, hgetL1] at h
                  have hstart1 : start + 1 < N_grid := by
                    rw [hLs'_eq] at hLsLen
                    simp only [List.length_cons] at hLsLen hlen
                    omega
                  let idx1 : Fin N_grid := ⟨start + 1, hstart1⟩
                  have hidx_eq : (⟨start + 1, by omega⟩ : Fin N_grid) = idx1 := Fin.ext rfl
                  have hsucc_eq : idx.succ = idx1.castSucc := Fin.ext rfl
                  rw [hidx_eq] at h
                  rw [hsucc_eq, Fin.snoc_castSucc]
                  exact h
              have hdI : Contains dI (h160ProfileData.dVal idx) := by
                have hd_eq :
                    h160ProfileData.dVal idx =
                      h160ProfileData.LVal idx -
                        (Fin.snoc h160ProfileData.LVal 0 : Fin (N_grid + 1) → ℝ) idx.succ := by
                  unfold ProfileData.dVal
                  rw [Fin.snoc_castSucc]
                rw [hd_eq]
                exact sub_sound hL0 hLNext
              have hdiv := divPos_sound honeSub_pos (sub_sound hzCurr' hzNext_succ) honeSub_sound
              have hstep_b := add_sound hbeta (mul_sound hspI (sub_sound hdiv hdE))
              have hbeta' : Contains beta'
                  (∑ i ∈ Finset.range (start + 1),
                    if hi : i < N_grid then
                      h160ProfileData.speedVal ⟨i, hi⟩ *
                        ((ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                            ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
                          (1 - h160ProfileData.hExt ⟨i, hi⟩ j.castSucc) -
                          (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                            Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
                    else 0) := by
                rw [Finset.sum_range_succ, dite_eq_left hstart_lt]
                exact hstep_b
              have hstep_g := add_sound hgamma (mul_sound hdI (sub_sound hzNext_succ heNext))
              have hgamma' : Contains gamma'
                  (∑ i ∈ Finset.range (start + 1),
                    if hi : i < N_grid then
                      h160ProfileData.dVal ⟨i, hi⟩ *
                        (ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
                          EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
                    else 0) := by
                rw [Finset.sum_range_succ, dite_eq_left hstart_lt]
                exact hstep_g
              have hlen' : (start + 1) + qs'.length = N_grid := by
                simp only [List.length_cons] at hlen; omega
              have hdusLen' : dus'.length = qs'.length := by
                simp only [List.length_cons] at hdusLen; omega
              have hspsLen' : sps'.length = qs'.length := by
                simp only [List.length_cons] at hspsLen; omega
              have hLsLen' : Ls'.length = qs'.length := by
                simp only [List.length_cons] at hLsLen; omega
              have hesLen' : (eNext :: es').length = qs'.length + 1 := by
                simp only [List.length_cons] at hesLen ⊢; omega
              have hqs' : ∀ k (hk : k < qs'.length),
                  h160ProfileData.hExt ⟨(start + 1) + k, by omega⟩ j.castSucc =
                    (qs'.getD k 0 : ℝ) / 10000000 ∧
                  5 * qs'.getD k 0 ≤ 4 * 10000000 := by
                intro k hk
                have h := hqs (k + 1) (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ] at h
                have hidx :
                    (⟨start + (k + 1), by omega⟩ : Fin N_grid) = ⟨(start + 1) + k, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [hidx] at h
              have hdus' : ∀ k (hk : k < dus'.length),
                  Contains (dus'.getD k (ofInt 0))
                    (uGrid (⟨(start + 1) + k, by omega⟩ : Fin N_grid).succ -
                     uGrid (⟨(start + 1) + k, by omega⟩ : Fin N_grid).castSucc) := by
                intro k hk
                have h := hdus (k + 1) (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ] at h
                have hidx :
                    (⟨start + (k + 1), by omega⟩ : Fin N_grid) = ⟨(start + 1) + k, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [hidx] at h
              have hdus'_lo : ∀ k < dus'.length, 0 ≤ (dus'.getD k (ofInt 0)).lo := by
                intro k hk
                have h := hdus_lo (k + 1) (by simp only [List.length_cons]; omega)
                rwa [List.getD_cons_succ] at h
              have hsps' : ∀ k (hk : k < sps'.length),
                  Contains (sps'.getD k (ofInt 0))
                    (h160ProfileData.speedVal ⟨(start + 1) + k, by omega⟩) := by
                intro k hk
                have h := hsps (k + 1) (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ] at h
                have hidx :
                    (⟨start + (k + 1), by omega⟩ : Fin N_grid) = ⟨(start + 1) + k, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [hidx] at h
              have hLs' : ∀ k (hk : k < Ls'.length),
                  Contains (Ls'.getD k (ofInt 0))
                    (h160ProfileData.LVal ⟨(start + 1) + k, by omega⟩) := by
                intro k hk
                have h := hLs (k + 1) (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ] at h
                have hidx :
                    (⟨start + (k + 1), by omega⟩ : Fin N_grid) = ⟨(start + 1) + k, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [hidx] at h
              have hes' : ∀ k (hk : k ≤ qs'.length),
                  Contains ((eNext :: es').getD k (ofInt 0))
                    (EFun (uGrid ⟨(start + 1) + k, by omega⟩)) := by
                intro k hk
                have h := hes (k + 1) (by simp only [List.length_cons]; omega)
                rw [List.getD_cons_succ] at h
                have hidx :
                    (⟨start + (k + 1), by omega⟩ : Fin (N_grid + 1)) = ⟨(start + 1) + k, by omega⟩ :=
                  Fin.ext (by dsimp only; omega)
                rwa [hidx] at h
              exact ih (start + 1) dus' sps' Ls' (eNext :: es') zNext beta' gamma'
                hlen' hdusLen' hspsLen' hLsLen' hesLen'
                hqs' hdus' hdus'_lo hsps' hLs' hes' hzNext hbeta' hgamma'

lemma evalCol_sound (j : Fin M_grid) {sps es : List Interval}
    (hsLen : sps.length = N_grid) (heLen : es.length = N_grid + 1)
    (hs : ∀ i : Fin N_grid, Contains (sps.getD i.val (ofInt 0)) (h160ProfileData.speedVal i))
    (he : ∀ i : Fin (N_grid + 1), Contains (es.getD i.val (ofInt 0)) (EFun (uGrid i))) :
    Contains (evalCol j.val sps es).1 (betaVal h160ProfileData j.castSucc) ∧
    Contains (evalCol j.val sps es).2 (gammaVal h160ProfileData j.castSucc) := by
  let qs := qRows.map (fun r => r.getD j.val 0)
  have hqsLen : qs.length = N_grid := by
    dsimp only [qs]
    rw [List.length_map, qRows_length]
  have hqs : ∀ k (hk : k < qs.length),
      h160ProfileData.hExt ⟨0 + k, by omega⟩ j.castSucc = (qs.getD k 0 : ℝ) / 10000000 ∧
      5 * qs.getD k 0 ≤ 4 * 10000000 := by
    intro k hk
    rw [hqsLen] at hk
    let idx : Fin N_grid := ⟨k, hk⟩
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = idx := Fin.ext (Nat.zero_add k)
    have hget : qs.getD k 0 = (qRows.getD idx.val []).getD j.val 0 := by
      dsimp only [qs, idx]
      exact map_getD_of_lt (fun r : List ℕ => r.getD j.val 0) qRows [] 0
        (by rw [qRows_length]; exact hk)
    have hrow := h160_row_sound idx
    rw [hidx, hExt_castSucc, hget]
    exact ⟨hrow.2.1 j, hrow.2.2 j⟩
  have hdus : ∀ k (hk : k < duIntList.length),
      Contains (duIntList.getD k (ofInt 0))
        (uGrid (⟨0 + k, by rw [duIntList_length] at hk; omega⟩ : Fin N_grid).succ -
         uGrid (⟨0 + k, by rw [duIntList_length] at hk; omega⟩ : Fin N_grid).castSucc) := by
    intro k hk
    rw [duIntList_length] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact duIntList_sound ⟨k, hk⟩
  have hdus_lo : ∀ k < duIntList.length, 0 ≤ (duIntList.getD k (ofInt 0)).lo := by
    intro k hk
    rw [duIntList_length] at hk
    exact duIntList_lo_nonneg ⟨k, hk⟩
  have hsps : ∀ k (hk : k < sps.length),
      Contains (sps.getD k (ofInt 0)) (h160ProfileData.speedVal ⟨0 + k, by omega⟩) := by
    intro k hk
    rw [hsLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact hs ⟨k, hk⟩
  have hLs : ∀ k (hk : k < LIntList.length),
      Contains (LIntList.getD k (ofInt 0))
        (h160ProfileData.LVal ⟨0 + k, by rw [LIntList_length] at hk; omega⟩) := by
    intro k hk
    rw [LIntList_length] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin N_grid) = ⟨k, hk⟩ := Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact h160_LIntList_sound ⟨k, hk⟩
  have hes : ∀ k (hk : k ≤ qs.length),
      Contains (es.getD k (ofInt 0)) (EFun (uGrid ⟨0 + k, by omega⟩)) := by
    intro k hk
    rw [hqsLen] at hk
    have hidx : (⟨0 + k, by omega⟩ : Fin (N_grid + 1)) = ⟨k, Nat.lt_succ_of_le hk⟩ :=
      Fin.ext (Nat.zero_add k)
    rw [hidx]
    exact he ⟨k, Nat.lt_succ_of_le hk⟩
  have hzCurr : Contains (ofInt 1) (ZFun h160ProfileData j.castSucc (uGrid ⟨0, by omega⟩)) := by
    have hidx0 : (⟨0, by omega⟩ : Fin (N_grid + 1)) = 0 := Fin.ext rfl
    rw [hidx0, uGrid_zero]
    unfold ZFun
    rw [HFun_zero h160ProfileData j.castSucc, neg_zero, add_zero, Real.exp_zero]
    simpa only [Int.cast_one] using ofInt_sound 1
  have hbeta0 : Contains { lo := 0, hi := 0 }
      (∑ i ∈ Finset.range 0,
        if hi : i < N_grid then
          h160ProfileData.speedVal ⟨i, hi⟩ *
            ((ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
              (1 - h160ProfileData.hExt ⟨i, hi⟩ j.castSucc) -
              (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
        else 0) := by
    rw [Finset.range_zero, Finset.sum_empty]
    exact zeroInterval_sound
  have hgamma0 : Contains { lo := 0, hi := 0 }
      (∑ i ∈ Finset.range 0,
        if hi : i < N_grid then
          h160ProfileData.dVal ⟨i, hi⟩ *
            (ZFun h160ProfileData j.castSucc (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
              EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
        else 0) := by
    rw [Finset.range_zero, Finset.sum_empty]
    exact zeroInterval_sound
  exact evalColAux_sound j 0 qs duIntList sps LIntList es
    (ofInt 1) { lo := 0, hi := 0 } { lo := 0, hi := 0 }
    (by rw [hqsLen]; omega)
    (by rw [duIntList_length, hqsLen])
    (by rw [hsLen, hqsLen])
    (by rw [LIntList_length, hqsLen])
    (by rw [heLen, hqsLen])
    hqs hdus hdus_lo hsps hLs hes hzCurr hbeta0 hgamma0

lemma betaVal_last_eq_zero (P : ProfileData) :
    betaVal P ⟨M_grid, by decide⟩ = 0 := by
  unfold betaVal
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ZFun_last P (uGrid i.castSucc), ZFun_last P (uGrid i.succ),
    hExt_last P i, sub_zero, div_one]
  dsimp only [EFun]
  ring

lemma gammaVal_last_eq_zero (P : ProfileData) :
    gammaVal P ⟨M_grid, by decide⟩ = 0 := by
  unfold gammaVal
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [ZFun_last P (uGrid i.succ), sub_self, mul_zero]

end KomlosConjecture.Numeric.Cert.ZColTheory

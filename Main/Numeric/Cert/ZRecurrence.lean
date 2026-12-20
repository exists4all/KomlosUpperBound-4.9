import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Main.Numeric.Interval
import Main.Init.PotentialsInit
import Main.Numeric.Cert.RowCheck
import Main.Numeric.Cert.FastExp
import Main.Numeric.Cert.GridIntervals
import Mathlib.Data.List.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Numeric.Cert.ZRecurrence

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.RowCheck
open KomlosConjecture.Numeric.Cert.FastExp
open KomlosConjecture.Numeric.Cert.GridIntervals

/-!
# Certified Step-by-Step Recurrence for `ZFun` and Potential Accumulators

Implements the exact-denominator scaling `q / 10^7 = (q * 10^25) / 10^32`, `List`-based row
recurrences for `ZFun P j (uGrid i)`, `speedVal`, `A0Val`, `B0Val`, `betaVal`, and `gammaVal`,
together with the bundled state `ZState`, literal containment checker `checkZStateSub`,
and inductive soundness invariant `ZStateSound`.
-/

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

private lemma mul_lo_nonneg {I J : Interval} {x y : ℝ}
    (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) (hx : Contains I x) (hy : Contains J y) :
    0 ≤ (mul I J).lo := by
  have hIhi : 0 ≤ I.hi := hI.trans (interval_lo_le_hi_of_contains hx)
  have hJhi : 0 ≤ J.hi := hJ.trans (interval_lo_le_hi_of_contains hy)
  have hp1 : 0 ≤ I.lo * J.lo := mul_nonneg hI hJ
  have hp2 : 0 ≤ I.lo * J.hi := mul_nonneg hI hJhi
  have hp3 : 0 ≤ I.hi * J.lo := mul_nonneg hIhi hJ
  have hp4 : 0 ≤ I.hi * J.hi := mul_nonneg hIhi hJhi
  have hpmin : 0 ≤ min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) :=
    le_min (le_min hp1 hp2) (le_min hp3 hp4)
  dsimp [mul, floorDiv]
  exact Int.ediv_nonneg hpmin Q_den_pos_int.le

private lemma getD_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private lemma duIntList_lo_nonneg (i : Fin N_grid) :
    0 ≤ (duIntList.getD i.val (ofInt 0)).lo := by
  rw [duIntList, getD_ofFn]
  exact ofRat_lo_nonneg_of_nonneg (uGridQ_succ_sub_pos i).le

private lemma getD_replicate_of_lt {α : Type*} {n m : ℕ} (hm : m < n) (a b : α) :
    (List.replicate n a).getD m b = a := by
  induction n generalizing m with
  | zero => omega
  | succ k ih =>
    cases m with
    | zero =>
      rw [List.replicate_succ, List.getD_cons_zero]
    | succ r =>
      rw [List.replicate_succ, List.getD_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hm)

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {j : ℕ}
    (hj : j < l₁.length) :
    (l₁ ++ l₂).getD j d = l₁.getD j d := by
  induction l₁ generalizing j with
  | nil =>
    simp at hj
  | cons a t ih =>
    cases j with
    | zero =>
      simp only [List.cons_append]
      rw [List.getD_cons_zero, List.getD_cons_zero]
    | succ k =>
      simp only [List.cons_append]
      rw [List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simp only [List.length_cons] at hj; omega)

private lemma getD_append_right_of_eq {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  induction l with
  | nil =>
    simp only [List.length_nil, List.nil_append]
    rw [List.getD_cons_zero]
  | cons a t ih =>
    simp only [List.length_cons, List.cons_append]
    rw [List.getD_cons_succ]
    exact ih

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

/-! ## 1. Exact Scaling for `h = q / 10^7` at `Q_den = 10^32` -/

def qToHScaled (q : ℕ) : ℤ :=
  (q : ℤ) * (10 ^ 25 : ℤ)

def oneSubHInterval (q : ℕ) : Interval :=
  { lo := (Q_den : ℤ) - qToHScaled q, hi := (Q_den : ℤ) - qToHScaled q }

private lemma qToHScaled_div_Q_den (q : ℕ) :
    ((qToHScaled q : ℤ) : ℝ) / (Q_den : ℝ) = (q : ℝ) / 10000000 := by
  unfold qToHScaled
  have h10 : (((10 ^ 25 : ℤ) : ℝ)) = (10 : ℝ) ^ 25 := by norm_num
  have hQ : (Q_den : ℝ) = 10000000 * (10 : ℝ) ^ 25 := by norm_num [Q_den]
  rw [Int.cast_mul, Int.cast_natCast, h10, hQ, mul_div_mul_right _ _ (by norm_num)]

private lemma qToHScaled_sound (q : ℕ) :
    Contains { lo := qToHScaled q, hi := qToHScaled q } ((q : ℝ) / 10000000) := by
  have h := qToHScaled_div_Q_den q
  exact ⟨le_of_eq h, le_of_eq h.symm⟩

lemma oneSubHInterval_sound (q : ℕ) :
    Contains (oneSubHInterval q) (1 - (q : ℝ) / 10000000) := by
  have heq :
      (((oneSubHInterval q).lo : ℤ) : ℝ) / (Q_den : ℝ) = 1 - (q : ℝ) / 10000000 := by
    dsimp [oneSubHInterval]
    rw [Int.cast_sub, Int.cast_natCast, sub_div, div_self Q_den_ne_zero, qToHScaled_div_Q_den]
  exact ⟨le_of_eq heq, le_of_eq heq.symm⟩

lemma oneSubHInterval_lo_pos {q : ℕ} (hq : 5 * q ≤ 4 * 10000000) :
    0 < (oneSubHInterval q).lo := by
  dsimp [oneSubHInterval, qToHScaled]
  have hqN : q ≤ 8000000 := by omega
  have hqZ : (q : ℤ) ≤ 8000000 := Int.ofNat_le.mpr hqN
  have h10_nonneg : (0 : ℤ) ≤ (10 ^ 25 : ℤ) := by norm_num
  have hmul : (q : ℤ) * (10 ^ 25 : ℤ) ≤ 8000000 * (10 ^ 25 : ℤ) :=
    Int.mul_le_mul_of_nonneg_right hqZ h10_nonneg
  have hQ : (8000000 : ℤ) * (10 ^ 25 : ℤ) < (Q_den : ℤ) := by
    norm_num [Q_den]
  linarith

/-! ## 2. Speed & `Z`-Row Helpers -/

def speedRowInterval : List ℕ → List Interval → Interval
  | [], _ => { lo := 0, hi := 0 }
  | _, [] => { lo := 0, hi := 0 }
  | q :: qs, dx :: dxs =>
      add (mul dx { lo := qToHScaled q, hi := qToHScaled q }) (speedRowInterval qs dxs)

def zNextRowAux : List Interval → List ℕ → Interval → List Interval
  | [], _, _ => []
  | _, [], _ => []
  | z :: zs, q :: qs, duI =>
      mul z (expNegFast (mul (oneSubHInterval q) duI)) :: zNextRowAux zs qs duI

def betaStepAux :
    List Interval → List Interval → List Interval → List ℕ → Interval → Interval → List Interval
  | beta :: betas, zPrev :: zPrevs, zNext :: zNexts, q :: qs, speedI, dE =>
      add beta (mul speedI (sub (divPos (sub zPrev zNext) (oneSubHInterval q)) dE)) ::
        betaStepAux betas zPrevs zNexts qs speedI dE
  | _, _, _, _, _, _ => []

def gammaStepAux : List Interval → List Interval → Interval → Interval → List Interval
  | [], _, _, _ => []
  | _, [], _, _ => []
  | gamma :: gammas, zNext :: zNexts, eNext, dI =>
      add gamma (mul dI (sub zNext eNext)) :: gammaStepAux gammas zNexts eNext dI

private lemma speedRowInterval_sound_aux (qs : List ℕ) (dxs : List Interval)
    (hlen : qs.length = dxs.length) (dxReal : ℕ → ℝ)
    (hdx : ∀ j < dxs.length, Contains (dxs.getD j (ofInt 0)) (dxReal j)) :
    Contains (speedRowInterval qs dxs)
      (∑ j ∈ Finset.range qs.length, dxReal j * ((qs.getD j 0 : ℝ) / 10000000)) := by
  induction qs generalizing dxs dxReal with
  | nil =>
    cases dxs with
    | nil =>
      dsimp only [speedRowInterval]
      simp only [List.length_nil, Finset.range_zero, Finset.sum_empty]
      exact zeroInterval_sound
    | cons _ _ =>
      simp at hlen
  | cons q qs' ih =>
    cases dxs with
    | nil =>
      simp at hlen
    | cons dx dxs' =>
      dsimp only [speedRowInterval]
      have hlen' : qs'.length = dxs'.length := by
        simp only [List.length_cons] at hlen
        omega
      have hdx0 : Contains dx (dxReal 0) := by
        have := hdx 0 (by simp)
        rwa [List.getD_cons_zero] at this
      have hq0 : Contains { lo := qToHScaled q, hi := qToHScaled q } ((q : ℝ) / 10000000) :=
        qToHScaled_sound q
      have hterm0 :
          Contains (mul dx { lo := qToHScaled q, hi := qToHScaled q })
            (dxReal 0 * ((q : ℝ) / 10000000)) :=
        mul_sound hdx0 hq0
      have hdx' : ∀ m < dxs'.length, Contains (dxs'.getD m (ofInt 0)) (dxReal (m + 1)) := by
        intro m hm
        have := hdx (m + 1) (by simp only [List.length_cons]; omega)
        rwa [List.getD_cons_succ] at this
      have hrest := ih dxs' hlen' (fun m => dxReal (m + 1)) hdx'
      have hsum :
          ∑ j ∈ Finset.range (q :: qs').length,
            dxReal j * (((q :: qs').getD j 0 : ℝ) / 10000000) =
          dxReal 0 * ((q : ℝ) / 10000000) +
            ∑ j ∈ Finset.range qs'.length, dxReal (j + 1) * ((qs'.getD j 0 : ℝ) / 10000000) := by
        simp only [List.length_cons]
        rw [Finset.sum_range_succ', add_comm, List.getD_cons_zero]
        congr 1
      rw [hsum]
      exact add_sound hterm0 hrest

lemma speedRowInterval_sound {P : ProfileData} {i : Fin N_grid} {r : List ℕ}
    (hr_len : r.length = M_grid)
    (hr_h : ∀ j : Fin M_grid, P.h i j = (r.getD j.val 0 : ℝ) / 10000000) :
    Contains (speedRowInterval r dxIntList) (P.speedVal i) := by
  have haux :=
    speedRowInterval_sound_aux r dxIntList (by rw [hr_len, dxIntList_length])
      (fun j => if hj : j < M_grid then dxGrid ⟨j, hj⟩ else 0)
      (fun j hj => by
        rw [dxIntList_length] at hj
        rw [dite_eq_left hj]
        exact dxIntList_sound ⟨j, hj⟩)
  have hsum :
      (∑ j ∈ Finset.range r.length,
        (if hj : j < M_grid then dxGrid ⟨j, hj⟩ else 0) * ((r.getD j 0 : ℝ) / 10000000)) =
      P.speedVal i := by
    rw [hr_len]
    unfold ProfileData.speedVal
    have h1 :
        ∑ j : Fin M_grid, dxGrid j * P.h i j =
          ∑ j : Fin M_grid,
            (if hj : (j : ℕ) < M_grid then dxGrid ⟨j, hj⟩ else 0) *
              ((r.getD j.val 0 : ℝ) / 10000000) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt, hr_h j]
    rw [h1, Fin.sum_univ_eq_sum_range
      (fun j =>
        (if hj : j < M_grid then dxGrid ⟨j, hj⟩ else 0) *
          ((r.getD j 0 : ℝ) / 10000000))
      M_grid]
  rwa [hsum] at haux

lemma zNextRowAux_length (zs : List Interval) (qs : List ℕ) (duI : Interval) :
    (zNextRowAux zs qs duI).length = min zs.length qs.length := by
  induction zs generalizing qs with
  | nil =>
    simp [zNextRowAux]
  | cons z zs' ih =>
    cases qs with
    | nil =>
      simp [zNextRowAux]
    | cons q qs' =>
      simp only [zNextRowAux, List.length_cons, ih qs']
      omega

lemma zNextRowAux_sound (zs : List Interval) (qs : List ℕ) (duI : Interval)
    (hlen : zs.length = qs.length)
    (du : ℝ) (hdu : Contains duI du) (hdu_lo : 0 ≤ duI.lo)
    (zReal : ℕ → ℝ) (hz : ∀ j < zs.length, Contains (zs.getD j (ofInt 0)) (zReal j))
    (hq_bound : ∀ j < qs.length, 5 * qs.getD j 0 ≤ 4 * 10000000) :
    ∀ j < zs.length,
      Contains ((zNextRowAux zs qs duI).getD j (ofInt 0))
        (zReal j * Real.exp (-(1 - (qs.getD j 0 : ℝ) / 10000000) * du)) := by
  induction zs generalizing qs zReal with
  | nil =>
    intro j hj
    simp at hj
  | cons z zs' ih =>
    cases qs with
    | nil =>
      simp at hlen
    | cons q qs' =>
      intro j hj
      cases j with
      | zero =>
        dsimp only [zNextRowAux]
        rw [List.getD_cons_zero, List.getD_cons_zero]
        have hz0 : Contains z (zReal 0) := by
          have := hz 0 (by simp)
          rwa [List.getD_cons_zero] at this
        have hq0 : 5 * q ≤ 4 * 10000000 := by
          have := hq_bound 0 (by simp)
          rwa [List.getD_cons_zero] at this
        have hone_pos : 0 < (oneSubHInterval q).lo := oneSubHInterval_lo_pos hq0
        have hone_sound : Contains (oneSubHInterval q) (1 - (q : ℝ) / 10000000) :=
          oneSubHInterval_sound q
        have harg_sound :
            Contains (mul (oneSubHInterval q) duI) ((1 - (q : ℝ) / 10000000) * du) :=
          mul_sound hone_sound hdu
        have harg_lo : 0 ≤ (mul (oneSubHInterval q) duI).lo :=
          mul_lo_nonneg hone_pos.le hdu_lo hone_sound hdu
        have hexp_sound :
            Contains (expNegFast (mul (oneSubHInterval q) duI))
              (Real.exp (-((1 - (q : ℝ) / 10000000) * du))) :=
          expNegFast_sound harg_lo harg_sound
        rw [← neg_mul] at hexp_sound
        exact mul_sound hz0 hexp_sound
      | succ k =>
        dsimp only [zNextRowAux]
        rw [List.getD_cons_succ, List.getD_cons_succ]
        have hlen' : zs'.length = qs'.length := by
          simp only [List.length_cons] at hlen
          omega
        have hk : k < zs'.length := by
          simp only [List.length_cons] at hj
          omega
        have hz' : ∀ m < zs'.length, Contains (zs'.getD m (ofInt 0)) (zReal (m + 1)) := by
          intro m hm
          have := hz (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at this
        have hq' : ∀ m < qs'.length, 5 * qs'.getD m 0 ≤ 4 * 10000000 := by
          intro m hm
          have := hq_bound (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at this
        exact ih qs' hlen' (fun m => zReal (m + 1)) hz' hq' k hk

lemma betaStepAux_length (betas zPrevs zNexts : List Interval) (qs : List ℕ)
    (speedI dE : Interval) :
    (betaStepAux betas zPrevs zNexts qs speedI dE).length =
      min (min betas.length zPrevs.length) (min zNexts.length qs.length) := by
  induction betas generalizing zPrevs zNexts qs with
  | nil =>
    simp [betaStepAux]
  | cons b bs ih =>
    cases zPrevs with
    | nil =>
      simp [betaStepAux]
    | cons zp zps =>
      cases zNexts with
      | nil =>
        simp [betaStepAux]
      | cons zn zns =>
        cases qs with
        | nil =>
          simp [betaStepAux]
        | cons q qs' =>
          simp only [betaStepAux, List.length_cons, ih zps zns qs']
          omega

lemma betaStepAux_sound
    (betas zPrevs zNexts : List Interval) (qs : List ℕ) (speedI dE : Interval)
    (hlen1 : betas.length = zPrevs.length)
    (hlen2 : zPrevs.length = zNexts.length)
    (hlen3 : zNexts.length = qs.length)
    (speedR dER : ℝ) (hSpeed : Contains speedI speedR) (hdE : Contains dE dER)
    (betaReal zPrevReal zNextReal : ℕ → ℝ)
    (hBeta : ∀ j < betas.length, Contains (betas.getD j (ofInt 0)) (betaReal j))
    (hzPrev : ∀ j < zPrevs.length, Contains (zPrevs.getD j (ofInt 0)) (zPrevReal j))
    (hzNext : ∀ j < zNexts.length, Contains (zNexts.getD j (ofInt 0)) (zNextReal j))
    (hq_bound : ∀ j < qs.length, 5 * qs.getD j 0 ≤ 4 * 10000000) :
    ∀ j < betas.length,
      Contains ((betaStepAux betas zPrevs zNexts qs speedI dE).getD j (ofInt 0))
        (betaReal j +
          speedR * ((zPrevReal j - zNextReal j) / (1 - (qs.getD j 0 : ℝ) / 10000000) - dER)) := by
  induction betas generalizing zPrevs zNexts qs betaReal zPrevReal zNextReal with
  | nil =>
    intro j hj
    simp at hj
  | cons b bs ih =>
    cases zPrevs with
    | nil =>
      simp at hlen1
    | cons zp zps =>
      cases zNexts with
      | nil =>
        simp at hlen2
      | cons zn zns =>
        cases qs with
        | nil =>
          simp at hlen3
        | cons q qs' =>
          intro j hj
          cases j with
          | zero =>
            dsimp only [betaStepAux]
            rw [List.getD_cons_zero, List.getD_cons_zero]
            have hb0 : Contains b (betaReal 0) := by
              have := hBeta 0 (by simp)
              rwa [List.getD_cons_zero] at this
            have hzp0 : Contains zp (zPrevReal 0) := by
              have := hzPrev 0 (by simp)
              rwa [List.getD_cons_zero] at this
            have hzn0 : Contains zn (zNextReal 0) := by
              have := hzNext 0 (by simp)
              rwa [List.getD_cons_zero] at this
            have hq0 : 5 * q ≤ 4 * 10000000 := by
              have := hq_bound 0 (by simp)
              rwa [List.getD_cons_zero] at this
            have hone_pos : 0 < (oneSubHInterval q).lo := oneSubHInterval_lo_pos hq0
            have hone_sound : Contains (oneSubHInterval q) (1 - (q : ℝ) / 10000000) :=
              oneSubHInterval_sound q
            have hdiv := divPos_sound hone_pos (sub_sound hzp0 hzn0) hone_sound
            exact add_sound hb0 (mul_sound hSpeed (sub_sound hdiv hdE))
          | succ k =>
            dsimp only [betaStepAux]
            rw [List.getD_cons_succ, List.getD_cons_succ]
            have hlen1' : bs.length = zps.length := by
              simp only [List.length_cons] at hlen1
              omega
            have hlen2' : zps.length = zns.length := by
              simp only [List.length_cons] at hlen2
              omega
            have hlen3' : zns.length = qs'.length := by
              simp only [List.length_cons] at hlen3
              omega
            have hk : k < bs.length := by
              simp only [List.length_cons] at hj
              omega
            have hBeta' : ∀ m < bs.length, Contains (bs.getD m (ofInt 0)) (betaReal (m + 1)) := by
              intro m hm
              have := hBeta (m + 1) (by simp only [List.length_cons]; omega)
              rwa [List.getD_cons_succ] at this
            have hzPrev' :
                ∀ m < zps.length, Contains (zps.getD m (ofInt 0)) (zPrevReal (m + 1)) := by
              intro m hm
              have := hzPrev (m + 1) (by simp only [List.length_cons]; omega)
              rwa [List.getD_cons_succ] at this
            have hzNext' :
                ∀ m < zns.length, Contains (zns.getD m (ofInt 0)) (zNextReal (m + 1)) := by
              intro m hm
              have := hzNext (m + 1) (by simp only [List.length_cons]; omega)
              rwa [List.getD_cons_succ] at this
            have hq' : ∀ m < qs'.length, 5 * qs'.getD m 0 ≤ 4 * 10000000 := by
              intro m hm
              have := hq_bound (m + 1) (by simp only [List.length_cons]; omega)
              rwa [List.getD_cons_succ] at this
            exact ih zps zns qs' hlen1' hlen2' hlen3'
              (fun m => betaReal (m + 1)) (fun m => zPrevReal (m + 1)) (fun m => zNextReal (m + 1))
              hBeta' hzPrev' hzNext' hq' k hk

lemma gammaStepAux_length (gammas zNexts : List Interval) (eNext dI : Interval) :
    (gammaStepAux gammas zNexts eNext dI).length = min gammas.length zNexts.length := by
  induction gammas generalizing zNexts with
  | nil =>
    simp [gammaStepAux]
  | cons g gs ih =>
    cases zNexts with
    | nil =>
      simp [gammaStepAux]
    | cons zn zns =>
      simp only [gammaStepAux, List.length_cons, ih zns]
      omega

lemma gammaStepAux_sound (gammas zNexts : List Interval) (eNext dI : Interval)
    (hlen : gammas.length = zNexts.length)
    (eNextR dIR : ℝ) (heNext : Contains eNext eNextR) (hdI : Contains dI dIR)
    (gammaReal zNextReal : ℕ → ℝ)
    (hGamma : ∀ j < gammas.length, Contains (gammas.getD j (ofInt 0)) (gammaReal j))
    (hzNext : ∀ j < zNexts.length, Contains (zNexts.getD j (ofInt 0)) (zNextReal j)) :
    ∀ j < gammas.length,
      Contains ((gammaStepAux gammas zNexts eNext dI).getD j (ofInt 0))
        (gammaReal j + dIR * (zNextReal j - eNextR)) := by
  induction gammas generalizing zNexts gammaReal zNextReal with
  | nil =>
    intro j hj
    simp at hj
  | cons g gs ih =>
    cases zNexts with
    | nil =>
      simp at hlen
    | cons zn zns =>
      intro j hj
      cases j with
      | zero =>
        dsimp only [gammaStepAux]
        rw [List.getD_cons_zero]
        have hg0 : Contains g (gammaReal 0) := by
          have := hGamma 0 (by simp)
          rwa [List.getD_cons_zero] at this
        have hzn0 : Contains zn (zNextReal 0) := by
          have := hzNext 0 (by simp)
          rwa [List.getD_cons_zero] at this
        exact add_sound hg0 (mul_sound hdI (sub_sound hzn0 heNext))
      | succ k =>
        dsimp only [gammaStepAux]
        rw [List.getD_cons_succ]
        have hlen' : gs.length = zns.length := by
          simp only [List.length_cons] at hlen
          omega
        have hk : k < gs.length := by
          simp only [List.length_cons] at hj
          omega
        have hGamma' : ∀ m < gs.length, Contains (gs.getD m (ofInt 0)) (gammaReal (m + 1)) := by
          intro m hm
          have := hGamma (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at this
        have hzNext' : ∀ m < zns.length, Contains (zns.getD m (ofInt 0)) (zNextReal (m + 1)) := by
          intro m hm
          have := hzNext (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at this
        exact ih zns hlen' (fun m => gammaReal (m + 1)) (fun m => zNextReal (m + 1))
          hGamma' hzNext' k hk

/-! ## 3. Bundled Accumulator State, Step Function, and Containment Checker -/

structure ZState where
  A0 : Interval
  B0 : Interval
  zRow : List Interval
  betaAcc : List Interval
  gammaAcc : List Interval
  deriving DecidableEq, Repr

def initZState : ZState :=
  { A0 := { lo := 0, hi := 0 }
    B0 := { lo := 0, hi := 0 }
    zRow := List.replicate (M_grid + 1) (ofInt 1)
    betaAcc := List.replicate (M_grid + 1) { lo := 0, hi := 0 }
    gammaAcc := List.replicate (M_grid + 1) { lo := 0, hi := 0 } }

def stepZState (i : ℕ) (r : List ℕ) (LI LNextI : Interval) (st : ZState) : ZState :=
  let rExt := r ++ [0]
  let duI := duIntList.getD i (ofInt 0)
  let speedI := speedRowInterval r dxIntList
  let zNext := zNextRowAux st.zRow rExt duI
  let ePrev := st.zRow.getD M_grid (ofInt 0)
  let eNext := zNext.getD M_grid (ofInt 0)
  let dE := sub ePrev eNext
  let dI := sub LI LNextI
  { A0 := add st.A0 (mul speedI dE)
    B0 := add st.B0 (mul LI dE)
    zRow := zNext
    betaAcc := betaStepAux st.betaAcc st.zRow zNext rExt speedI dE
    gammaAcc := gammaStepAux st.gammaAcc zNext eNext dI }

def IntervalSub (outer inner : Interval) : Prop :=
  outer.lo ≤ inner.lo ∧ inner.hi ≤ outer.hi

def listIntervalSub : List Interval → List Interval → Prop
  | [], [] => True
  | a :: as, b :: bs => IntervalSub a b ∧ listIntervalSub as bs
  | _, _ => False

def ZStateContains (spec st : ZState) : Prop :=
  spec.zRow.length = M_grid + 1 ∧
  spec.betaAcc.length = M_grid + 1 ∧
  spec.gammaAcc.length = M_grid + 1 ∧
  IntervalSub spec.A0 st.A0 ∧
  IntervalSub spec.B0 st.B0 ∧
  listIntervalSub spec.zRow st.zRow ∧
  listIntervalSub spec.betaAcc st.betaAcc ∧
  listIntervalSub spec.gammaAcc st.gammaAcc

def ZStateLe (st spec : ZState) : Prop :=
  ZStateContains spec st

def checkIntervalSub (outer inner : Interval) : Bool :=
  decide (outer.lo ≤ inner.lo) && decide (inner.hi ≤ outer.hi)

def checkListSub : List Interval → List Interval → Bool
  | [], [] => true
  | a :: as, b :: bs => checkIntervalSub a b && checkListSub as bs
  | _, _ => false

def checkZStateSub (spec st : ZState) : Bool :=
  (spec.zRow.length == M_grid + 1) &&
  (spec.betaAcc.length == M_grid + 1) &&
  (spec.gammaAcc.length == M_grid + 1) &&
  checkIntervalSub spec.A0 st.A0 &&
  checkIntervalSub spec.B0 st.B0 &&
  checkListSub spec.zRow st.zRow &&
  checkListSub spec.betaAcc st.betaAcc &&
  checkListSub spec.gammaAcc st.gammaAcc

lemma checkIntervalSub_iff (outer inner : Interval) :
    checkIntervalSub outer inner = true ↔ IntervalSub outer inner := by
  unfold checkIntervalSub IntervalSub
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨decide_eq_true h1, decide_eq_true h2⟩

lemma checkListSub_iff (l₁ l₂ : List Interval) :
    checkListSub l₁ l₂ = true ↔ listIntervalSub l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simp [checkListSub, listIntervalSub]
    | cons b bs => simp [checkListSub, listIntervalSub]
  | cons a as ih =>
    cases l₂ with
    | nil => simp [checkListSub, listIntervalSub]
    | cons b bs =>
      unfold checkListSub listIntervalSub
      rw [Bool.and_eq_true, checkIntervalSub_iff, ih]

lemma checkZStateSub_iff (spec st : ZState) :
    checkZStateSub spec st = true ↔ ZStateContains spec st := by
  unfold checkZStateSub ZStateContains
  simp only [Bool.and_eq_true, beq_iff_eq, checkIntervalSub_iff, checkListSub_iff, and_assoc]

instance (spec st : ZState) : Decidable (ZStateContains spec st) :=
  decidable_of_iff (checkZStateSub spec st = true) (checkZStateSub_iff spec st)

instance (st spec : ZState) : Decidable (ZStateLe st spec) :=
  decidable_of_iff (checkZStateSub spec st = true) (checkZStateSub_iff spec st)

private lemma listIntervalSub_getD {l₁ l₂ : List Interval} (h : listIntervalSub l₁ l₂)
    {j : ℕ} (hj : j < l₁.length) :
    (l₁.getD j (ofInt 0)).lo ≤ (l₂.getD j (ofInt 0)).lo ∧
      (l₂.getD j (ofInt 0)).hi ≤ (l₁.getD j (ofInt 0)).hi := by
  induction l₁ generalizing l₂ j with
  | nil =>
    simp at hj
  | cons a as ih =>
    cases l₂ with
    | nil =>
      simp [listIntervalSub] at h
    | cons b bs =>
      unfold listIntervalSub at h
      cases j with
      | zero =>
        rw [List.getD_cons_zero, List.getD_cons_zero]
        exact h.1
      | succ k =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        exact ih h.2 (by simp only [List.length_cons] at hj; omega)

/-! ## 4. Soundness Invariant and Main Theorems -/

structure ZStateSound (P : ProfileData) (k : ℕ) (hk : k ≤ N_grid) (st : ZState) : Prop where
  zLen : st.zRow.length = M_grid + 1
  betaLen : st.betaAcc.length = M_grid + 1
  gammaLen : st.gammaAcc.length = M_grid + 1
  A0_sound : Contains st.A0
    (∑ i ∈ Finset.range k,
      if hi : i < N_grid then
        P.speedVal ⟨i, hi⟩ *
          (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
            Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ))
      else 0)
  B0_sound : Contains st.B0
    (∑ i ∈ Finset.range k,
      if hi : i < N_grid then
        P.LVal ⟨i, hi⟩ *
          (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
            Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ))
      else 0)
  z_sound : ∀ j : Fin (M_grid + 1),
    Contains (st.zRow.getD j.val (ofInt 0)) (ZFun P j (uGrid ⟨k, Nat.lt_succ_of_le hk⟩))
  beta_sound : ∀ j : Fin (M_grid + 1),
    Contains (st.betaAcc.getD j.val (ofInt 0))
      (∑ i ∈ Finset.range k,
        if hi : i < N_grid then
          P.speedVal ⟨i, hi⟩ *
            ((ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
              (1 - P.hExt ⟨i, hi⟩ j) -
              (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
        else 0)
  gamma_sound : ∀ j : Fin (M_grid + 1),
    Contains (st.gammaAcc.getD j.val (ofInt 0))
      (∑ i ∈ Finset.range k,
        if hi : i < N_grid then
          P.dVal ⟨i, hi⟩ *
            (ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
              EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
        else 0)

lemma ZFun_step (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) :
    ZFun P j (uGrid i.succ) =
      ZFun P j (uGrid i.castSucc) *
        Real.exp (-(1 - P.hExt i j) * (uGrid i.succ - uGrid i.castSucc)) := by
  have hle : uGrid i.castSucc ≤ uGrid i.succ :=
    uGrid_strictMono.monotone (Fin.castSucc_le_succ i)
  have hu : uGrid i.succ ∈ Set.Icc (uGrid i.castSucc) (uGrid i.succ) := ⟨hle, le_rfl⟩
  unfold ZFun
  rw [HFun_on_interval P i j hu]
  have hexp_eq :
      -uGrid i.succ + (P.HFun j (uGrid i.castSucc) + (uGrid i.succ - uGrid i.castSucc) * P.hExt i j) =
        (-uGrid i.castSucc + P.HFun j (uGrid i.castSucc)) +
          (-(1 - P.hExt i j) * (uGrid i.succ - uGrid i.castSucc)) := by
    ring
  rw [hexp_eq, Real.exp_add]

lemma initZState_sound (P : ProfileData) : ZStateSound P 0 (Nat.zero_le _) initZState := by
  refine
    { zLen := by simp [initZState]
      betaLen := by simp [initZState]
      gammaLen := by simp [initZState]
      A0_sound := ?_
      B0_sound := ?_
      z_sound := fun j => ?_
      beta_sound := fun j => ?_
      gamma_sound := fun j => ?_ }
  · exact zeroInterval_sound
  · exact zeroInterval_sound
  · dsimp [initZState]
    rw [getD_replicate_of_lt j.isLt, uGrid_zero]
    have hz0 : ZFun P j 0 = ((1 : ℤ) : ℝ) := by
      unfold ZFun
      rw [HFun_zero P j, neg_zero, add_zero, Real.exp_zero, Int.cast_one]
    rw [hz0]
    exact ofInt_sound 1
  · dsimp [initZState]
    rw [getD_replicate_of_lt j.isLt]
    exact zeroInterval_sound
  · dsimp [initZState]
    rw [getD_replicate_of_lt j.isLt]
    exact zeroInterval_sound

lemma stepZState_sound {P : ProfileData} {i : ℕ} (hi : i < N_grid) {r : List ℕ}
    (hr_len : r.length = M_grid)
    (hr_h : ∀ j : Fin M_grid, P.h ⟨i, hi⟩ j = (r.getD j.val 0 : ℝ) / 10000000)
    (hr_b : ∀ j : Fin M_grid, 5 * r.getD j.val 0 ≤ 4 * 10000000)
    {LI LNextI : Interval}
    (hL : Contains LI (P.LVal ⟨i, hi⟩))
    (hLNext : Contains LNextI ((Fin.snoc P.LVal 0 : Fin (N_grid + 1) → ℝ) ⟨i + 1, Nat.succ_lt_succ hi⟩))
    {st : ZState} (hst : ZStateSound P i hi.le st) :
    ZStateSound P (i + 1) hi (stepZState i r LI LNextI st) := by
  let idx : Fin N_grid := ⟨i, hi⟩
  let rExt : List ℕ := r ++ [0]
  let duI : Interval := duIntList.getD i (ofInt 0)
  let speedI : Interval := speedRowInterval r dxIntList
  let zNext : List Interval := zNextRowAux st.zRow rExt duI
  let ePrev : Interval := st.zRow.getD M_grid (ofInt 0)
  let eNext : Interval := zNext.getD M_grid (ofInt 0)
  let dE : Interval := sub ePrev eNext
  let dI : Interval := sub LI LNextI
  have hcast_eq : (⟨i, Nat.lt_succ_of_le hi.le⟩ : Fin (N_grid + 1)) = idx.castSucc := Fin.ext rfl
  have hsucc_eq : (⟨i + 1, Nat.lt_succ_of_le hi⟩ : Fin (N_grid + 1)) = idx.succ := Fin.ext rfl
  have hrExt_len : rExt.length = M_grid + 1 := by
    simp [rExt, hr_len]
  have hrExt_h : ∀ j : Fin (M_grid + 1),
      P.hExt idx j = (rExt.getD j.val 0 : ℝ) / 10000000 := by
    intro j
    by_cases hj : j.val < M_grid
    · let j' : Fin M_grid := ⟨j.val, hj⟩
      have hj_eq : j = j'.castSucc := Fin.ext rfl
      have hget : rExt.getD j.val 0 = r.getD j'.val 0 := by
        dsimp [rExt, j']
        exact getD_append_left r [0] 0 (by rw [hr_len]; exact hj)
      rw [hget, hj_eq, hExt_castSucc, hr_h j']
    · have hj_val : j.val = M_grid := by
        have := j.isLt
        omega
      have hj_eq : j = ⟨M_grid, by decide⟩ := Fin.ext hj_val
      have hget : rExt.getD j.val 0 = 0 := by
        dsimp [rExt]
        rw [hj_val, ← hr_len]
        exact getD_append_right_of_eq r 0 0
      rw [hget, hj_eq, hExt_last]
      norm_num
  have hrExt_b : ∀ j < rExt.length, 5 * rExt.getD j 0 ≤ 4 * 10000000 := by
    intro j hj
    rw [hrExt_len] at hj
    by_cases hjM : j < M_grid
    · have hget : rExt.getD j 0 = r.getD j 0 := by
        dsimp [rExt]
        exact getD_append_left r [0] 0 (by rw [hr_len]; exact hjM)
      rw [hget]
      exact hr_b ⟨j, hjM⟩
    · have hj_val : j = M_grid := by omega
      have hget : rExt.getD j 0 = 0 := by
        dsimp [rExt]
        rw [hj_val, ← hr_len]
        exact getD_append_right_of_eq r 0 0
      rw [hget]
      norm_num
  have hdu : Contains duI (uGrid idx.succ - uGrid idx.castSucc) :=
    duIntList_sound idx
  have hdu_lo : 0 ≤ duI.lo :=
    duIntList_lo_nonneg idx
  have hSpeed : Contains speedI (P.speedVal idx) :=
    speedRowInterval_sound hr_len hr_h
  have hzNext_len : zNext.length = M_grid + 1 := by
    dsimp [zNext]
    rw [zNextRowAux_length, hst.zLen, hrExt_len, min_self]
  have hzNext : ∀ j : Fin (M_grid + 1),
      Contains (zNext.getD j.val (ofInt 0)) (ZFun P j (uGrid idx.succ)) := by
    intro j
    let zReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then ZFun P ⟨m, hm⟩ (uGrid idx.castSucc) else 0
    have hzPrev : ∀ m < st.zRow.length, Contains (st.zRow.getD m (ofInt 0)) (zReal m) := by
      intro m hm
      rw [hst.zLen] at hm
      dsimp only [zReal]
      rw [dite_eq_left hm, ← hcast_eq]
      exact hst.z_sound ⟨m, hm⟩
    have hstep := zNextRowAux_sound st.zRow rExt duI
      (by rw [hst.zLen, hrExt_len])
      (uGrid idx.succ - uGrid idx.castSucc) hdu hdu_lo
      zReal hzPrev hrExt_b j.val (by rw [hst.zLen]; exact j.isLt)
    dsimp only [zReal] at hstep
    rw [dite_eq_left j.isLt, ← hrExt_h j] at hstep
    change Contains (zNext.getD j.val (ofInt 0))
      (ZFun P j (uGrid idx.castSucc) *
        Real.exp (-(1 - P.hExt idx j) * (uGrid idx.succ - uGrid idx.castSucc))) at hstep
    rwa [← ZFun_step P idx j] at hstep
  let jLast : Fin (M_grid + 1) := ⟨M_grid, by decide⟩
  have hePrev : Contains ePrev (Real.exp (-uGrid idx.castSucc)) := by
    have h := hst.z_sound jLast
    rw [hcast_eq, ZFun_last] at h
    exact h
  have heNext_EFun : Contains eNext (EFun (uGrid idx.succ)) := by
    have h := hzNext jLast
    rw [ZFun_last] at h
    exact h
  have heNext : Contains eNext (Real.exp (-uGrid idx.succ)) := heNext_EFun
  have hdE : Contains dE (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ)) :=
    sub_sound hePrev heNext
  have hd_eq :
      P.LVal idx - (Fin.snoc P.LVal 0 : Fin (N_grid + 1) → ℝ) ⟨i + 1, Nat.succ_lt_succ hi⟩ =
        P.dVal idx := by
    have h1 : (Fin.snoc P.LVal 0 : Fin (N_grid + 1) → ℝ) idx.castSucc = P.LVal idx := by
      rw [Fin.snoc_castSucc]
    have h2 : (⟨i + 1, Nat.succ_lt_succ hi⟩ : Fin (N_grid + 1)) = idx.succ := Fin.ext rfl
    rw [← h1, h2]
    rfl
  have hdI : Contains dI (P.dVal idx) := by
    rw [← hd_eq]
    exact sub_sound hL hLNext
  change ZStateSound P (i + 1) hi
    { A0 := add st.A0 (mul speedI dE)
      B0 := add st.B0 (mul LI dE)
      zRow := zNext
      betaAcc := betaStepAux st.betaAcc st.zRow zNext rExt speedI dE
      gammaAcc := gammaStepAux st.gammaAcc zNext eNext dI }
  refine
    { zLen := hzNext_len
      betaLen := by
        rw [betaStepAux_length, hst.betaLen, hst.zLen, hzNext_len, hrExt_len, min_self, min_self]
      gammaLen := by
        rw [gammaStepAux_length, hst.gammaLen, hzNext_len, min_self]
      A0_sound := ?_
      B0_sound := ?_
      z_sound := fun j => ?_
      beta_sound := fun j => ?_
      gamma_sound := fun j => ?_ }
  · rw [Finset.sum_range_succ, dite_eq_left hi]
    exact add_sound hst.A0_sound (mul_sound hSpeed hdE)
  · rw [Finset.sum_range_succ, dite_eq_left hi]
    exact add_sound hst.B0_sound (mul_sound hL hdE)
  · rw [hsucc_eq]
    exact hzNext j
  · let betaReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then
        ∑ k ∈ Finset.range i,
          if hk : k < N_grid then
            P.speedVal ⟨k, hk⟩ *
              ((ZFun P ⟨m, hm⟩ (uGrid (⟨k, hk⟩ : Fin N_grid).castSucc) -
                  ZFun P ⟨m, hm⟩ (uGrid (⟨k, hk⟩ : Fin N_grid).succ)) /
                (1 - P.hExt ⟨k, hk⟩ ⟨m, hm⟩) -
                (Real.exp (-uGrid (⟨k, hk⟩ : Fin N_grid).castSucc) -
                  Real.exp (-uGrid (⟨k, hk⟩ : Fin N_grid).succ)))
          else 0
      else 0
    let zPrevReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then ZFun P ⟨m, hm⟩ (uGrid idx.castSucc) else 0
    let zNextReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then ZFun P ⟨m, hm⟩ (uGrid idx.succ) else 0
    have hBeta : ∀ m < st.betaAcc.length,
        Contains (st.betaAcc.getD m (ofInt 0)) (betaReal m) := by
      intro m hm
      rw [hst.betaLen] at hm
      dsimp only [betaReal]
      rw [dite_eq_left hm]
      exact hst.beta_sound ⟨m, hm⟩
    have hzPrev : ∀ m < st.zRow.length,
        Contains (st.zRow.getD m (ofInt 0)) (zPrevReal m) := by
      intro m hm
      rw [hst.zLen] at hm
      dsimp only [zPrevReal]
      rw [dite_eq_left hm, ← hcast_eq]
      exact hst.z_sound ⟨m, hm⟩
    have hzNext' : ∀ m < zNext.length,
        Contains (zNext.getD m (ofInt 0)) (zNextReal m) := by
      intro m hm
      rw [hzNext_len] at hm
      dsimp only [zNextReal]
      rw [dite_eq_left hm]
      exact hzNext ⟨m, hm⟩
    have hstep := betaStepAux_sound st.betaAcc st.zRow zNext rExt speedI dE
      (by rw [hst.betaLen, hst.zLen])
      (by rw [hst.zLen, hzNext_len])
      (by rw [hzNext_len, hrExt_len])
      (P.speedVal idx) (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ))
      hSpeed hdE betaReal zPrevReal zNextReal hBeta hzPrev hzNext' hrExt_b j.val
      (by rw [hst.betaLen]; exact j.isLt)
    dsimp only [betaReal, zPrevReal, zNextReal] at hstep
    rw [dite_eq_left j.isLt, dite_eq_left j.isLt, dite_eq_left j.isLt, ← hrExt_h j] at hstep
    rw [Finset.sum_range_succ, dite_eq_left hi]
    exact hstep
  · let gammaReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then
        ∑ k ∈ Finset.range i,
          if hk : k < N_grid then
            P.dVal ⟨k, hk⟩ *
              (ZFun P ⟨m, hm⟩ (uGrid (⟨k, hk⟩ : Fin N_grid).succ) -
                EFun (uGrid (⟨k, hk⟩ : Fin N_grid).succ))
          else 0
      else 0
    let zNextReal : ℕ → ℝ := fun m =>
      if hm : m < M_grid + 1 then ZFun P ⟨m, hm⟩ (uGrid idx.succ) else 0
    have hGamma : ∀ m < st.gammaAcc.length,
        Contains (st.gammaAcc.getD m (ofInt 0)) (gammaReal m) := by
      intro m hm
      rw [hst.gammaLen] at hm
      dsimp only [gammaReal]
      rw [dite_eq_left hm]
      exact hst.gamma_sound ⟨m, hm⟩
    have hzNext' : ∀ m < zNext.length,
        Contains (zNext.getD m (ofInt 0)) (zNextReal m) := by
      intro m hm
      rw [hzNext_len] at hm
      dsimp only [zNextReal]
      rw [dite_eq_left hm]
      exact hzNext ⟨m, hm⟩
    have hstep := gammaStepAux_sound st.gammaAcc zNext eNext dI
      (by rw [hst.gammaLen, hzNext_len])
      (EFun (uGrid idx.succ)) (P.dVal idx)
      heNext_EFun hdI gammaReal zNextReal hGamma hzNext' j.val
      (by rw [hst.gammaLen]; exact j.isLt)
    dsimp only [gammaReal, zNextReal] at hstep
    rw [dite_eq_left j.isLt, dite_eq_left j.isLt] at hstep
    rw [Finset.sum_range_succ, dite_eq_left hi]
    exact hstep

lemma ZStateSound_of_checkSub {P : ProfileData} {k : ℕ} {hk : k ≤ N_grid} {st spec : ZState}
    (hst : ZStateSound P k hk st) (hsub : checkZStateSub spec st = true) :
    ZStateSound P k hk spec := by
  have hcont : ZStateContains spec st := (checkZStateSub_iff spec st).mp hsub
  rcases hcont with ⟨hzLen, hbetaLen, hgammaLen, hA0, hB0, hz, hbeta, hgamma⟩
  refine
    { zLen := hzLen
      betaLen := hbetaLen
      gammaLen := hgammaLen
      A0_sound := contains_of_le_of_le hA0.1 hA0.2 hst.A0_sound
      B0_sound := contains_of_le_of_le hB0.1 hB0.2 hst.B0_sound
      z_sound := fun j => ?_
      beta_sound := fun j => ?_
      gamma_sound := fun j => ?_ }
  · have hj := listIntervalSub_getD hz (by rw [hzLen]; exact j.isLt)
    exact contains_of_le_of_le hj.1 hj.2 (hst.z_sound j)
  · have hj := listIntervalSub_getD hbeta (by rw [hbetaLen]; exact j.isLt)
    exact contains_of_le_of_le hj.1 hj.2 (hst.beta_sound j)
  · have hj := listIntervalSub_getD hgamma (by rw [hgammaLen]; exact j.isLt)
    exact contains_of_le_of_le hj.1 hj.2 (hst.gamma_sound j)

lemma ZStateSound_last_to_vals {P : ProfileData} {st : ZState}
    (hst : ZStateSound P N_grid le_rfl st) :
    Contains st.A0 (A0Val P) ∧ Contains st.B0 (B0Val P) ∧
    (∀ j : Fin (M_grid + 1), Contains (st.betaAcc.getD j.val (ofInt 0)) (betaVal P j)) ∧
    (∀ j : Fin (M_grid + 1), Contains (st.gammaAcc.getD j.val (ofInt 0)) (gammaVal P j)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum :
        A0Val P =
          ∑ i ∈ Finset.range N_grid,
            if hi : i < N_grid then
              P.speedVal ⟨i, hi⟩ *
                (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                  Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ))
            else 0 := by
      unfold A0Val
      exact sum_fin_eq_sum_range_dite fun idx =>
        P.speedVal idx * (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ))
    rw [hsum]
    exact hst.A0_sound
  · have hsum :
        B0Val P =
          ∑ i ∈ Finset.range N_grid,
            if hi : i < N_grid then
              P.LVal ⟨i, hi⟩ *
                (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                  Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ))
            else 0 := by
      unfold B0Val
      exact sum_fin_eq_sum_range_dite fun idx =>
        P.LVal idx * (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ))
    rw [hsum]
    exact hst.B0_sound
  · intro j
    have hsum :
        betaVal P j =
          ∑ i ∈ Finset.range N_grid,
            if hi : i < N_grid then
              P.speedVal ⟨i, hi⟩ *
                ((ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                    ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).succ)) /
                  (1 - P.hExt ⟨i, hi⟩ j) -
                  (Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).castSucc) -
                    Real.exp (-uGrid (⟨i, hi⟩ : Fin N_grid).succ)))
            else 0 := by
      unfold betaVal
      exact sum_fin_eq_sum_range_dite fun idx =>
        P.speedVal idx *
          ((ZFun P j (uGrid idx.castSucc) - ZFun P j (uGrid idx.succ)) /
            (1 - P.hExt idx j) -
            (Real.exp (-uGrid idx.castSucc) - Real.exp (-uGrid idx.succ)))
    rw [hsum]
    exact hst.beta_sound j
  · intro j
    have hsum :
        gammaVal P j =
          ∑ i ∈ Finset.range N_grid,
            if hi : i < N_grid then
              P.dVal ⟨i, hi⟩ *
                (ZFun P j (uGrid (⟨i, hi⟩ : Fin N_grid).succ) -
                  EFun (uGrid (⟨i, hi⟩ : Fin N_grid).succ))
            else 0 := by
      unfold gammaVal
      exact sum_fin_eq_sum_range_dite fun idx =>
        P.dVal idx * (ZFun P j (uGrid idx.succ) - EFun (uGrid idx.succ))
    rw [hsum]
    exact hst.gamma_sound j

end KomlosConjecture.Numeric.Cert.ZRecurrence

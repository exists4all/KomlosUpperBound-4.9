import Main.Grid.CertificateGrid
import Main.Init.PsiFunction
import Main.Numeric.Interval
import Main.Numeric.ScalarComparison
import Main.Init.PotentialsInit
import Main.Numeric.Cert.GridIntervals
import Main.Numeric.Cert.BoxCoverTheory
import Main.Numeric.Cert.PsiIntervals
import Main.Numeric.Cert.ZColTheory
import Mathlib.Data.List.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Numeric.Cert.Stage9dTheory

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.BoxCoverTheory
open KomlosConjecture.Numeric.Cert.PsiIntervals

def zipMulList : List Interval → List Interval → List Interval
  | a :: as, b :: bs => mul a b :: zipMulList as bs
  | _, _ => []

lemma zipMulList_length {as bs : List Interval} (h : as.length = bs.length) :
    (zipMulList as bs).length = as.length := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at h
      omega
    | cons b bs =>
      simp only [zipMulList, List.length_cons] at h ⊢
      rw [ih (by omega)]

lemma zipMulList_sound {as bs : List Interval} {f g : ℕ → ℝ}
    (hlen : as.length = bs.length)
    (ha : ∀ j < as.length, Contains (as.getD j (ofInt 0)) (f j))
    (hb : ∀ j < bs.length, Contains (bs.getD j (ofInt 0)) (g j)) :
    ∀ j < as.length, Contains ((zipMulList as bs).getD j (ofInt 0)) (f j * g j) := by
  induction as generalizing bs f g with
  | nil =>
    intro j hj
    simp only [List.length_nil] at hj
    omega
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons b bs =>
      intro j hj
      cases j with
      | zero =>
        dsimp only [zipMulList]
        rw [List.getD_cons_zero]
        have ha0 : Contains a (f 0) := by
          have h := ha 0 (by simp)
          rwa [List.getD_cons_zero] at h
        have hb0 : Contains b (g 0) := by
          have h := hb 0 (by simp)
          rwa [List.getD_cons_zero] at h
        exact mul_sound ha0 hb0
      | succ k =>
        dsimp only [zipMulList]
        rw [List.getD_cons_succ]
        have hlen' : as.length = bs.length := by
          simp only [List.length_cons] at hlen
          omega
        let f' : ℕ → ℝ := fun m => f (m + 1)
        let g' : ℕ → ℝ := fun m => g (m + 1)
        have ha' : ∀ m < as.length, Contains (as.getD m (ofInt 0)) (f' m) := by
          intro m hm
          have h := ha (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at h
        have hb' : ∀ m < bs.length, Contains (bs.getD m (ofInt 0)) (g' m) := by
          intro m hm
          have h := hb (m + 1) (by simp only [List.length_cons]; omega)
          rwa [List.getD_cons_succ] at h
        have hk : k < as.length := by
          simp only [List.length_cons] at hj
          omega
        exact ih hlen' ha' hb' k hk

lemma xInvSqrtTwoPiList_length_eq : xInvSqrtTwoPiList.length = M_grid :=
  xInvSqrtTwoPiList_length

lemma xInvSqrtTwoPiList_sound_eq (j : Fin M_grid) :
    Contains (xInvSqrtTwoPiList.getD j.val (ofInt 0)) (xGrid j.succ / Real.sqrt (2 * Real.pi)) :=
  xInvSqrtTwoPiList_sound j

lemma adjDiff_fin_sound {xs : List Interval} {f : Fin (M_grid + 1) → ℝ}
    (hlen : xs.length = M_grid + 1)
    (hx : ∀ j : Fin (M_grid + 1), Contains (xs.getD j.val (ofInt 0)) (f j))
    (j : Fin M_grid) :
    Contains ((adjDiffList xs).getD j.val (ofInt 0)) (f j.castSucc - f j.succ) :=
  adjDiffList_sound hlen hx j

lemma r1_check_sound {b : Fin M_grid → ℝ} {J1 JD1 JD50 : Interval}
    (hJ1 : Contains J1 (JFun b 1)) (hJD1 : Contains JD1 (JDeriv b 1))
    (hJD50 : Contains JD50 (JDeriv b (1 / 50)))
    (hcheck : 0 ≤ (sub (sub J1 JD1) (mul (ofRat (1 / 25)) JD50)).lo) :
    0 ≤ JFun b 1 - JDeriv b 1 - (1 / 25 : ℝ) * JDeriv b (1 / 50) := by
  have h125 : Contains (ofRat (1 / 25)) (1 / 25 : ℝ) := by
    have h := ofRat_sound (1 / 25 : ℚ)
    have hq : ((1 / 25 : ℚ) : ℝ) = (1 / 25 : ℝ) := by norm_num
    rwa [hq] at h
  exact contains_nonneg_of_lo_nonneg hcheck
    (sub_sound (sub_sound hJ1 hJD1) (mul_sound h125 hJD50))

lemma r3_check_sound {b : Fin M_grid → ℝ} {JR3 : Interval}
    (hJR3 : Contains JR3 (JDeriv2Region3Sum b)) (hcheck : JR3.hi ≤ 0) :
    JDeriv2Region3Sum b ≤ 0 := by
  have h1 : (JR3.hi : ℝ) ≤ 0 := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hcheck
  have h2 : (JR3.hi : ℝ) / (Q_den : ℝ) ≤ 0 := by
    rw [div_le_iff₀ Q_den_pos, zero_mul]
    exact h1
  exact hJR3.2.trans h2

lemma A_margin_check_sound {P : ProfileData} {A0I JA1I : Interval}
    (hA0 : Contains A0I (A0Val P)) (hJA1 : Contains JA1I (JFun (bAVal P) 1))
    (hcheck : (ofRat deltaCertQ).hi < (sub A0I JA1I).lo) :
    deltaCert < AVal P := by
  unfold AVal
  exact delta_lt_of_check (sub_sound hA0 hJA1) hcheck

lemma BA_margin_check_sound {P : ProfileData} {A0I B0I JA1I JB1I : Interval}
    (hA0 : Contains A0I (A0Val P)) (hB0 : Contains B0I (B0Val P))
    (hJA1 : Contains JA1I (JFun (bAVal P) 1)) (hJB1 : Contains JB1I (JFun (bBVal P) 1))
    (hcheck : (sub (add B0I JB1I) (sub A0I JA1I)).hi < (ofRat deltaCertQ).lo) :
    BVal P - AVal P < deltaCert := by
  unfold AVal BVal
  exact sub_lt_delta_of_check (sub_sound hA0 hJA1) (add_sound hB0 hJB1) hcheck

end KomlosConjecture.Numeric.Cert.Stage9dTheory

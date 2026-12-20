import Main.Grid.CertificateGrid
import Main.Numeric.CertificateData
import Main.Numeric.ScalarComparison
import Main.Init.PotentialsInit
import Main.Numeric.Cert.ProfileConstruct
import Main.Numeric.Cert.Region2CoverCheck
import Main.Numeric.Cert.CoeffsAndMargins
import Main.Numeric.Cert.R2FastTheory

namespace KomlosConjecture.Numeric.Cert.R2All

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.CertificateData
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.ProfileConstruct
open KomlosConjecture.Numeric.Cert.Region2CoverCheck
open KomlosConjecture.Numeric.Cert.CoeffsAndMargins
open KomlosConjecture.Numeric.Cert.R2FastTheory

def bAXNat : List ℕ := bAXList.map toFastNat
def bBXNat : List ℕ := bBXList.map toFastNat
def targetANat : ℕ := toFastTargetNat JD1AInt
def targetBNat : ℕ := toFastTargetNat JD1BInt

theorem bAXNat_length : bAXNat.length = M_grid := by
  unfold bAXNat
  rw [List.length_map, bAXList_length]

theorem bBXNat_length : bBXNat.length = M_grid := by
  unfold bBXNat
  rw [List.length_map, bBXList_length]

private lemma bAXNat_sound (j : Fin M_grid) :
    ((bAXNat.getD j.val 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
      bAVal h160ProfileData j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) := by
  have hj : j.val < bAXList.length := by rw [bAXList_length]; exact j.isLt
  have hget : bAXNat.getD j.val 0 = toFastNat (bAXList.getD j.val (KomlosConjecture.Numeric.Interval.ofInt 0)) := by
    unfold bAXNat
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rw [hget]
  exact toFastNat_sound
    (mul_nonneg (bAVal_nonneg h160ProfileData j) (div_nonneg (xGrid_succ_pos j).le (Real.sqrt_nonneg _)))
    (h160_bAX_sound j)

private lemma bBXNat_sound (j : Fin M_grid) :
    ((bBXNat.getD j.val 0 : ℕ) : ℝ) / (S_fast : ℝ) ≤
      bBVal h160ProfileData j * (xGrid j.succ / Real.sqrt (2 * Real.pi)) := by
  have hj : j.val < bBXList.length := by rw [bBXList_length]; exact j.isLt
  have hget : bBXNat.getD j.val 0 = toFastNat (bBXList.getD j.val (KomlosConjecture.Numeric.Interval.ofInt 0)) := by
    unfold bBXNat
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  rw [hget]
  exact toFastNat_sound
    (mul_nonneg (bBVal_nonneg h160ProfileData j) (div_nonneg (xGrid_succ_pos j).le (Real.sqrt_nonneg _)))
    (h160_bBX_sound j)

private lemma targetANat_sound :
    JDeriv (bAVal h160ProfileData) 1 ≤ (targetANat : ℝ) / (S_fast : ℝ) :=
  toFastTargetNat_sound (JDeriv_nonneg (bAVal_nonneg h160ProfileData) one_pos) h160_JD1A_sound

private lemma targetBNat_sound :
    JDeriv (bBVal h160ProfileData) 1 ≤ (targetBNat : ℝ) / (S_fast : ℝ) :=
  toFastTargetNat_sound (JDeriv_nonneg (bBVal_nonneg h160ProfileData) one_pos) h160_JD1B_sound

theorem r2a_fast_check : checkR2ListFastQ bAXNat targetANat region2BoxesQ = true := by decide +kernel
theorem r2b_fast_check : checkR2ListFastQ bBXNat targetBNat region2BoxesQ = true := by decide +kernel

theorem h160_R2_A :
    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50, ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ z ∧ z ≤ hi ∧
      JDeriv (bAVal h160ProfileData) 1 ≤ JDerivBoxLower (bAVal h160ProfileData) lo hi := by
  intro z hz
  obtain ⟨p, hp, _, hlo, hhi⟩ := region2BoxesQ_cover z hz
  have hres := checkR2ListFastQ_sound (bAVal_nonneg h160ProfileData)
    bAXNat_length bAXNat_sound targetANat_sound r2a_fast_check p hp
  exact ⟨(p.1 : ℝ), (p.2 : ℝ), hres.1, hlo, hhi, hres.2⟩

theorem h160_R2_B :
    ∀ z ∈ Set.Icc (5 / 4 : ℝ) 50, ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ z ∧ z ≤ hi ∧
      JDeriv (bBVal h160ProfileData) 1 ≤ JDerivBoxLower (bBVal h160ProfileData) lo hi := by
  intro z hz
  obtain ⟨p, hp, _, hlo, hhi⟩ := region2BoxesQ_cover z hz
  have hres := checkR2ListFastQ_sound (bBVal_nonneg h160ProfileData)
    bBXNat_length bBXNat_sound targetBNat_sound r2b_fast_check p hp
  exact ⟨(p.1 : ℝ), (p.2 : ℝ), hres.1, hlo, hhi, hres.2⟩

end KomlosConjecture.Numeric.Cert.R2All

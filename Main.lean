import Main.Foundation.Basic
import Main.Assembly.MatrixTheorem
import Main.Numeric.Certificate

open scoped BigOperators
open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Assembly.MatrixTheorem
open KomlosConjecture.Numeric.Certificate

export KomlosConjecture.Foundation.Basic (signR komlosConstant)

/-- Universal Komlós discrepancy bound with constant `C = 998681 / 200000 = 4.993405`. -/
theorem komlos_4993405
    {d n : ℕ}
    (A : Fin d → Fin n → ℝ)
    (K : ℝ)
    (hK : 0 < K)
    (hcol : ∀ j, (∑ i, (A i j) ^ 2) ≤ K ^ 2) :
    ∃ ε : Fin n → Bool,
      ∀ i,
        |∑ j, signR (ε j) * A i j| <
          komlosConstant * K :=
  komlos_of_certified_profile
    h160ProfileData deltaCert deltaCert_pos
    h160_tangentA h160_tangentB
    h160_A_margin h160_BA_margin h160_C_margin
    A K hK hcol

/-- Non-strict version covering `K = 0` as well. -/
theorem komlos_4993405_nonneg
    {d n : ℕ}
    (A : Fin d → Fin n → ℝ)
    (K : ℝ)
    (hK : 0 ≤ K)
    (hcol : ∀ j, (∑ i, (A i j) ^ 2) ≤ K ^ 2) :
    ∃ ε : Fin n → Bool,
      ∀ i,
        |∑ j, signR (ε j) * A i j| ≤
          komlosConstant * K := by
  rcases hK.eq_or_lt with rfl | hpos
  · refine ⟨fun _ => true, fun i => ?_⟩
    have hzero : ∀ j : Fin n, A i j = 0 := fun j => by
      have hj : ∑ k : Fin d, (A k j) ^ 2 ≤ 0 := by simpa using hcol j
      have hle : (A i j) ^ 2 ≤ ∑ k : Fin d, (A k j) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
      have hsq : (A i j) ^ 2 = 0 := le_antisymm (hle.trans hj) (sq_nonneg (A i j))
      exact sq_eq_zero_iff.mp hsq
    have hsum : ∑ j : Fin n, signR true * A i j = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hzero j, mul_zero]
    rw [hsum, abs_zero, mul_zero]
  · obtain ⟨ε, hε⟩ := komlos_4993405 A K hpos hcol
    exact ⟨ε, fun i => (hε i).le⟩

#print axioms komlos_4993405
#print axioms komlos_4993405_nonneg

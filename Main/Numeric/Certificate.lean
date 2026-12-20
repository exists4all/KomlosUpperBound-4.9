import Main.Foundation.Basic
import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Main.Numeric.ScalarComparison
import Main.Init.PotentialsInit
import Main.Numeric.Cert.BoxCoverTheory
import Main.Numeric.Cert.CMarginCheck
import Main.Numeric.Cert.ProfileConstruct
import Main.Numeric.Cert.CoeffsAndMargins
import Main.Numeric.Cert.R2All

namespace KomlosConjecture.Numeric.Certificate

open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Numeric.ScalarComparison
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.BoxCoverTheory
open KomlosConjecture.Numeric.Cert.CMarginCheck
open KomlosConjecture.Numeric.Cert.ProfileConstruct
open KomlosConjecture.Numeric.Cert.CoeffsAndMargins
open KomlosConjecture.Numeric.Cert.R2All

export KomlosConjecture.Numeric.Cert.BoxCoverTheory (deltaCert deltaCert_pos)
export KomlosConjecture.Numeric.Cert.CMarginCheck (h160_C_margin)
export KomlosConjecture.Numeric.Cert.ProfileConstruct (h160ProfileData)
export KomlosConjecture.Numeric.Cert.CoeffsAndMargins (h160_A_margin h160_BA_margin)

theorem h160_tangentA :
    ∀ s : ℝ, 0 ≤ s →
      JFun (bAVal h160ProfileData) s ≤
        JFun (bAVal h160ProfileData) 1 + (s - 1) * JDeriv (bAVal h160ProfileData) 1 :=
  tangent_ineq_of_regions
    (bAVal_nonneg h160ProfileData)
    h160_R1_A
    h160_R2_A
    h160_R3_A

theorem h160_tangentB :
    ∀ s : ℝ, 0 ≤ s →
      JFun (bBVal h160ProfileData) s ≤
        JFun (bBVal h160ProfileData) 1 + (s - 1) * JDeriv (bBVal h160ProfileData) 1 :=
  tangent_ineq_of_regions
    (bBVal_nonneg h160ProfileData)
    h160_R1_B
    h160_R2_B
    h160_R3_B

end KomlosConjecture.Numeric.Certificate

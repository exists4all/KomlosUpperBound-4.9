import Main.Foundation.Basic
import Main.Numeric.Interval
import Main.Numeric.IntervalTranscendentals
import Main.Numeric.Cert.BoxCoverTheory
import Mathlib.Tactic.NormNum

namespace KomlosConjecture.Numeric.Cert.CMarginCheck

open KomlosConjecture.Foundation.Basic
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.IntervalTranscendentals
open KomlosConjecture.Numeric.Cert.BoxCoverTheory

theorem komlosConstant_lo_pos : 0 < (ofRat komlosConstantQ).lo := by
  decide +kernel

theorem pi_div_C_lt_delta_int :
    (divPos piInterval (ofRat komlosConstantQ)).hi < (ofRat deltaCertQ).lo := by
  decide +kernel

theorem h160_C_margin : Real.pi / komlosConstant < deltaCert :=
  pi_div_komlosConstant_lt_delta_of_check komlosConstant_lo_pos pi_div_C_lt_delta_int

end KomlosConjecture.Numeric.Cert.CMarginCheck

import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.Cert.PsiIntervals
import Main.Numeric.Cert.ZColTheory

namespace KomlosConjecture.Numeric.Cert.PsiCache_00

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.PsiIntervals
open KomlosConjecture.Numeric.Cert.ZColTheory

def p1C_000 : Interval := { lo := 0, hi := 100000001 }
def d1C_000 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_000 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_000 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_000 : Interval := { lo := 227533620000817116695686726198, hi := 227533620000817116695886726199 }
theorem p1C_ok_000 : checkIntervalSub p1C_000 (psiAtOneInt ⟨0, by decide⟩) = true := by decide +kernel
theorem d1C_ok_000 : checkIntervalSub d1C_000 (psiDerivAtOneInt ⟨0, by decide⟩) = true := by decide +kernel
theorem d50C_ok_000 : checkIntervalSub d50C_000 (psiDerivAt1_50Int ⟨0, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_000 : checkIntervalSub gm3C_000 (gMin3Int ⟨0, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_000 : checkIntervalSub xinvC_000 (xInvSqrtTwoPiList.getD 0 (ofInt 0)) = true := by decide +kernel

def p1C_001 : Interval := { lo := 0, hi := 100000001 }
def d1C_001 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_001 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_001 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_001 : Interval := { lo := 456804137864235890770830602978, hi := 456804137864235890771030602979 }
theorem p1C_ok_001 : checkIntervalSub p1C_001 (psiAtOneInt ⟨1, by decide⟩) = true := by decide +kernel
theorem d1C_ok_001 : checkIntervalSub d1C_001 (psiDerivAtOneInt ⟨1, by decide⟩) = true := by decide +kernel
theorem d50C_ok_001 : checkIntervalSub d50C_001 (psiDerivAt1_50Int ⟨1, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_001 : checkIntervalSub gm3C_001 (gMin3Int ⟨1, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_001 : checkIntervalSub xinvC_001 (xInvSqrtTwoPiList.getD 1 (ofInt 0)) = true := by decide +kernel

def p1C_002 : Interval := { lo := 0, hi := 100000001 }
def d1C_002 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_002 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_002 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_002 : Interval := { lo := 687831517933504617137738034369, hi := 687831517933504617137938034370 }
theorem p1C_ok_002 : checkIntervalSub p1C_002 (psiAtOneInt ⟨2, by decide⟩) = true := by decide +kernel
theorem d1C_ok_002 : checkIntervalSub d1C_002 (psiDerivAtOneInt ⟨2, by decide⟩) = true := by decide +kernel
theorem d50C_ok_002 : checkIntervalSub d50C_002 (psiDerivAt1_50Int ⟨2, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_002 : checkIntervalSub gm3C_002 (gMin3Int ⟨2, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_002 : checkIntervalSub xinvC_002 (xInvSqrtTwoPiList.getD 2 (ofInt 0)) = true := by decide +kernel

def p1C_003 : Interval := { lo := 0, hi := 100000001 }
def d1C_003 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_003 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_003 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_003 : Interval := { lo := 920636031695613872169006292156, hi := 920636031695613872169206292157 }
theorem p1C_ok_003 : checkIntervalSub p1C_003 (psiAtOneInt ⟨3, by decide⟩) = true := by decide +kernel
theorem d1C_ok_003 : checkIntervalSub d1C_003 (psiDerivAtOneInt ⟨3, by decide⟩) = true := by decide +kernel
theorem d50C_ok_003 : checkIntervalSub d50C_003 (psiDerivAt1_50Int ⟨3, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_003 : checkIntervalSub gm3C_003 (gMin3Int ⟨3, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_003 : checkIntervalSub xinvC_003 (xInvSqrtTwoPiList.getD 3 (ofInt 0)) = true := by decide +kernel

def p1C_004 : Interval := { lo := 0, hi := 100000001 }
def d1C_004 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_004 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_004 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_004 : Interval := { lo := 1155238263710712387856886660041, hi := 1155238263710712387857086660042 }
theorem p1C_ok_004 : checkIntervalSub p1C_004 (psiAtOneInt ⟨4, by decide⟩) = true := by decide +kernel
theorem d1C_ok_004 : checkIntervalSub d1C_004 (psiDerivAtOneInt ⟨4, by decide⟩) = true := by decide +kernel
theorem d50C_ok_004 : checkIntervalSub d50C_004 (psiDerivAt1_50Int ⟨4, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_004 : checkIntervalSub gm3C_004 (gMin3Int ⟨4, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_004 : checkIntervalSub xinvC_004 (xInvSqrtTwoPiList.getD 4 (ofInt 0)) = true := by decide +kernel

def p1C_005 : Interval := { lo := 0, hi := 100000001 }
def d1C_005 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_005 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_005 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_005 : Interval := { lo := 1391659117679416318395060674189, hi := 1391659117679416318395260674190 }
theorem p1C_ok_005 : checkIntervalSub p1C_005 (psiAtOneInt ⟨5, by decide⟩) = true := by decide +kernel
theorem d1C_ok_005 : checkIntervalSub d1C_005 (psiDerivAtOneInt ⟨5, by decide⟩) = true := by decide +kernel
theorem d50C_ok_005 : checkIntervalSub d50C_005 (psiDerivAt1_50Int ⟨5, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_005 : checkIntervalSub gm3C_005 (gMin3Int ⟨5, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_005 : checkIntervalSub xinvC_005 (xInvSqrtTwoPiList.getD 5 (ofInt 0)) = true := by decide +kernel

def p1C_006 : Interval := { lo := 0, hi := 100000001 }
def d1C_006 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_006 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_006 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_006 : Interval := { lo := 1629919822651767750338201023078, hi := 1629919822651767750338401023079 }
theorem p1C_ok_006 : checkIntervalSub p1C_006 (psiAtOneInt ⟨6, by decide⟩) = true := by decide +kernel
theorem d1C_ok_006 : checkIntervalSub d1C_006 (psiDerivAtOneInt ⟨6, by decide⟩) = true := by decide +kernel
theorem d50C_ok_006 : checkIntervalSub d50C_006 (psiDerivAt1_50Int ⟨6, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_006 : checkIntervalSub gm3C_006 (gMin3Int ⟨6, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_006 : checkIntervalSub xinvC_006 (xInvSqrtTwoPiList.getD 6 (ofInt 0)) = true := by decide +kernel

def p1C_007 : Interval := { lo := 0, hi := 100000001 }
def d1C_007 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_007 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_007 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_007 : Interval := { lo := 1870041939381715677843397155942, hi := 1870041939381715677843597155943 }
theorem p1C_ok_007 : checkIntervalSub p1C_007 (psiAtOneInt ⟨7, by decide⟩) = true := by decide +kernel
theorem d1C_ok_007 : checkIntervalSub d1C_007 (psiDerivAtOneInt ⟨7, by decide⟩) = true := by decide +kernel
theorem d50C_ok_007 : checkIntervalSub d50C_007 (psiDerivAt1_50Int ⟨7, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_007 : checkIntervalSub gm3C_007 (gMin3Int ⟨7, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_007 : checkIntervalSub xinvC_007 (xInvSqrtTwoPiList.getD 7 (ofInt 0)) = true := by decide +kernel

def p1C_008 : Interval := { lo := 0, hi := 100000001 }
def d1C_008 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_008 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_008 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_008 : Interval := { lo := 2112047366831114177329026199652, hi := 2112047366831114177329226199653 }
theorem p1C_ok_008 : checkIntervalSub p1C_008 (psiAtOneInt ⟨8, by decide⟩) = true := by decide +kernel
theorem d1C_ok_008 : checkIntervalSub d1C_008 (psiDerivAtOneInt ⟨8, by decide⟩) = true := by decide +kernel
theorem d50C_ok_008 : checkIntervalSub d50C_008 (psiDerivAt1_50Int ⟨8, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_008 : checkIntervalSub gm3C_008 (gMin3Int ⟨8, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_008 : checkIntervalSub xinvC_008 (xInvSqrtTwoPiList.getD 8 (ofInt 0)) = true := by decide +kernel

def p1C_009 : Interval := { lo := 0, hi := 100000001 }
def d1C_009 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_009 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_009 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_009 : Interval := { lo := 2355958348827358334290920038982, hi := 2355958348827358334291120038983 }
theorem p1C_ok_009 : checkIntervalSub p1C_009 (psiAtOneInt ⟨9, by decide⟩) = true := by decide +kernel
theorem d1C_ok_009 : checkIntervalSub d1C_009 (psiDerivAtOneInt ⟨9, by decide⟩) = true := by decide +kernel
theorem d50C_ok_009 : checkIntervalSub d50C_009 (psiDerivAt1_50Int ⟨9, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_009 : checkIntervalSub gm3C_009 (gMin3Int ⟨9, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_009 : checkIntervalSub xinvC_009 (xInvSqrtTwoPiList.getD 9 (ofInt 0)) = true := by decide +kernel

def p1C_010 : Interval := { lo := 0, hi := 100000001 }
def d1C_010 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_010 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_010 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_010 : Interval := { lo := 2601797480878908769173461260441, hi := 2601797480878908769173661260442 }
theorem p1C_ok_010 : checkIntervalSub p1C_010 (psiAtOneInt ⟨10, by decide⟩) = true := by decide +kernel
theorem d1C_ok_010 : checkIntervalSub d1C_010 (psiDerivAtOneInt ⟨10, by decide⟩) = true := by decide +kernel
theorem d50C_ok_010 : checkIntervalSub d50C_010 (psiDerivAt1_50Int ⟨10, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_010 : checkIntervalSub gm3C_010 (gMin3Int ⟨10, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_010 : checkIntervalSub xinvC_010 (xInvSqrtTwoPiList.getD 10 (ofInt 0)) = true := by decide +kernel

def p1C_011 : Interval := { lo := 0, hi := 100000001 }
def d1C_011 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_011 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_011 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_011 : Interval := { lo := 2849587717153090556713800428102, hi := 2849587717153090556714000428103 }
theorem p1C_ok_011 : checkIntervalSub p1C_011 (psiAtOneInt ⟨11, by decide⟩) = true := by decide +kernel
theorem d1C_ok_011 : checkIntervalSub d1C_011 (psiDerivAtOneInt ⟨11, by decide⟩) = true := by decide +kernel
theorem d50C_ok_011 : checkIntervalSub d50C_011 (psiDerivAt1_50Int ⟨11, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_011 : checkIntervalSub gm3C_011 (gMin3Int ⟨11, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_011 : checkIntervalSub xinvC_011 (xInvSqrtTwoPiList.getD 11 (ofInt 0)) = true := by decide +kernel

def p1C_012 : Interval := { lo := 0, hi := 100000001 }
def d1C_012 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_012 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_012 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_012 : Interval := { lo := 3099352377620692119453664210645, hi := 3099352377620692119453864210646 }
theorem p1C_ok_012 : checkIntervalSub p1C_012 (psiAtOneInt ⟨12, by decide⟩) = true := by decide +kernel
theorem d1C_ok_012 : checkIntervalSub d1C_012 (psiDerivAtOneInt ⟨12, by decide⟩) = true := by decide +kernel
theorem d50C_ok_012 : checkIntervalSub d50C_012 (psiDerivAt1_50Int ⟨12, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_012 : checkIntervalSub gm3C_012 (gMin3Int ⟨12, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_012 : checkIntervalSub xinvC_012 (xInvSqrtTwoPiList.getD 12 (ofInt 0)) = true := by decide +kernel

def p1C_013 : Interval := { lo := 0, hi := 100000002 }
def d1C_013 : Interval := { lo := -100000000, hi := 100000001 }
def d50C_013 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_013 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_013 : Interval := { lo := 3351115155372034494695446903448, hi := 3351115155372034494695646903449 }
theorem p1C_ok_013 : checkIntervalSub p1C_013 (psiAtOneInt ⟨13, by decide⟩) = true := by decide +kernel
theorem d1C_ok_013 : checkIntervalSub d1C_013 (psiDerivAtOneInt ⟨13, by decide⟩) = true := by decide +kernel
theorem d50C_ok_013 : checkIntervalSub d50C_013 (psiDerivAt1_50Int ⟨13, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_013 : checkIntervalSub gm3C_013 (gMin3Int ⟨13, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_013 : checkIntervalSub xinvC_013 (xInvSqrtTwoPiList.getD 13 (ofInt 0)) = true := by decide +kernel

def p1C_014 : Interval := { lo := 0, hi := 100018351 }
def d1C_014 : Interval := { lo := -99990825, hi := 100009176 }
def d50C_014 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_014 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_014 : Interval := { lo := 3604900124109331427168087288563, hi := 3604900124109331427168287288564 }
theorem p1C_ok_014 : checkIntervalSub p1C_014 (psiAtOneInt ⟨14, by decide⟩) = true := by decide +kernel
theorem d1C_ok_014 : checkIntervalSub d1C_014 (psiDerivAtOneInt ⟨14, by decide⟩) = true := by decide +kernel
theorem d50C_ok_014 : checkIntervalSub d50C_014 (psiDerivAt1_50Int ⟨14, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_014 : checkIntervalSub gm3C_014 (gMin3Int ⟨14, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_014 : checkIntervalSub xinvC_014 (xInvSqrtTwoPiList.getD 14 (ofInt 0)) = true := by decide +kernel

def p1C_015 : Interval := { lo := 0, hi := 150257373 }
def d1C_015 : Interval := { lo := -74871314, hi := 125128687 }
def d50C_015 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_015 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_015 : Interval := { lo := 3860731745820316238128410257429, hi := 3860731745820316238128610257430 }
theorem p1C_ok_015 : checkIntervalSub p1C_015 (psiAtOneInt ⟨15, by decide⟩) = true := by decide +kernel
theorem d1C_ok_015 : checkIntervalSub d1C_015 (psiDerivAtOneInt ⟨15, by decide⟩) = true := by decide +kernel
theorem d50C_ok_015 : checkIntervalSub d50C_015 (psiDerivAt1_50Int ⟨15, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_015 : checkIntervalSub gm3C_015 (gMin3Int ⟨15, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_015 : checkIntervalSub xinvC_015 (xInvSqrtTwoPiList.getD 15 (ofInt 0)) = true := by decide +kernel

def p1C_016 : Interval := { lo := 0, hi := 34948112050 }
def d1C_016 : Interval := { lo := 17324056024, hi := 17524056025 }
def d50C_016 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_016 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_016 : Interval := { lo := 4118634878638272586019586043856, hi := 4118634878638272586019786043857 }
theorem p1C_ok_016 : checkIntervalSub p1C_016 (psiAtOneInt ⟨16, by decide⟩) = true := by decide +kernel
theorem d1C_ok_016 : checkIntervalSub d1C_016 (psiDerivAtOneInt ⟨16, by decide⟩) = true := by decide +kernel
theorem d50C_ok_016 : checkIntervalSub d50C_016 (psiDerivAt1_50Int ⟨16, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_016 : checkIntervalSub gm3C_016 (gMin3Int ⟨16, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_016 : checkIntervalSub xinvC_016 (xInvSqrtTwoPiList.getD 16 (ofInt 0)) = true := by decide +kernel

def p1C_017 : Interval := { lo := 0, hi := 8250345832670 }
def d1C_017 : Interval := { lo := 4125022916334, hi := 4125222916335 }
def d50C_017 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_017 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_017 : Interval := { lo := 4378634784893773294462722609035, hi := 4378634784893773294462922609036 }
theorem p1C_ok_017 : checkIntervalSub p1C_017 (psiAtOneInt ⟨17, by decide⟩) = true := by decide +kernel
theorem d1C_ok_017 : checkIntervalSub d1C_017 (psiDerivAtOneInt ⟨17, by decide⟩) = true := by decide +kernel
theorem d50C_ok_017 : checkIntervalSub d50C_017 (psiDerivAt1_50Int ⟨17, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_017 : checkIntervalSub gm3C_017 (gMin3Int ⟨17, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_017 : checkIntervalSub xinvC_017 (xInvSqrtTwoPiList.getD 17 (ofInt 0)) = true := by decide +kernel

def p1C_018 : Interval := { lo := 0, hi := 832743596038495 }
def d1C_018 : Interval := { lo := 416371648019247, hi := 416371848019248 }
def d50C_018 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_018 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_018 : Interval := { lo := 4640757139363604620933966411481, hi := 4640757139363604620934166411482 }
theorem p1C_ok_018 : checkIntervalSub p1C_018 (psiAtOneInt ⟨18, by decide⟩) = true := by decide +kernel
theorem d1C_ok_018 : checkIntervalSub d1C_018 (psiDerivAtOneInt ⟨18, by decide⟩) = true := by decide +kernel
theorem d50C_ok_018 : checkIntervalSub d50C_018 (psiDerivAt1_50Int ⟨18, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_018 : checkIntervalSub gm3C_018 (gMin3Int ⟨18, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_018 : checkIntervalSub xinvC_018 (xInvSqrtTwoPiList.getD 18 (ofInt 0)) = true := by decide +kernel

def p1C_019 : Interval := { lo := 0, hi := 42377977614773423 }
def d1C_019 : Interval := { lo := 21188988657386711, hi := 21188988857386712 }
def d50C_019 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_019 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_019 : Interval := { lo := 4905028037722532925491040081160, hi := 4905028037722532925491240081161 }
theorem p1C_ok_019 : checkIntervalSub p1C_019 (psiAtOneInt ⟨19, by decide⟩) = true := by decide +kernel
theorem d1C_ok_019 : checkIntervalSub d1C_019 (psiDerivAtOneInt ⟨19, by decide⟩) = true := by decide +kernel
theorem d50C_ok_019 : checkIntervalSub d50C_019 (psiDerivAt1_50Int ⟨19, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_019 : checkIntervalSub gm3C_019 (gMin3Int ⟨19, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_019 : checkIntervalSub xinvC_019 (xInvSqrtTwoPiList.getD 19 (ofInt 0)) = true := by decide +kernel

def p1C_020 : Interval := { lo := 19808277603296217, hi := 19808277803296218 }
def d1C_020 : Interval := { lo := 618212413277116617, hi := 618212413477116618 }
def d50C_020 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_020 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_020 : Interval := { lo := 5171474005203756936258460036186, hi := 5171474005203756936258660036187 }
theorem p1C_ok_020 : checkIntervalSub p1C_020 (psiAtOneInt ⟨20, by decide⟩) = true := by decide +kernel
theorem d1C_ok_020 : checkIntervalSub d1C_020 (psiDerivAtOneInt ⟨20, by decide⟩) = true := by decide +kernel
theorem d50C_ok_020 : checkIntervalSub d50C_020 (psiDerivAt1_50Int ⟨20, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_020 : checkIntervalSub gm3C_020 (gMin3Int ⟨20, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_020 : checkIntervalSub xinvC_020 (xInvSqrtTwoPiList.getD 20 (ofInt 0)) = true := by decide +kernel

def p1C_021 : Interval := { lo := 403203084979011077, hi := 403203085179011078 }
def d1C_021 : Interval := { lo := 11426482813794984771, hi := 11426482813994984772 }
def d50C_021 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_021 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_021 : Interval := { lo := 5440122005474081971908255362741, hi := 5440122005474081971908455362742 }
theorem p1C_ok_021 : checkIntervalSub p1C_021 (psiAtOneInt ⟨21, by decide⟩) = true := by decide +kernel
theorem d1C_ok_021 : checkIntervalSub d1C_021 (psiDerivAtOneInt ⟨21, by decide⟩) = true := by decide +kernel
theorem d50C_ok_021 : checkIntervalSub d50C_021 (psiDerivAt1_50Int ⟨21, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_021 : checkIntervalSub gm3C_021 (gMin3Int ⟨21, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_021 : checkIntervalSub xinvC_021 (xInvSqrtTwoPiList.getD 21 (ofInt 0)) = true := by decide +kernel

def p1C_022 : Interval := { lo := 5599398669634243070, hi := 5599398669834243071 }
def d1C_022 : Interval := { lo := 144714004892592848289, hi := 144714004892792848290 }
def d50C_022 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_022 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_022 : Interval := { lo := 5710999449730052858476306252172, hi := 5710999449730052858476506252173 }
theorem p1C_ok_022 : checkIntervalSub p1C_022 (psiAtOneInt ⟨22, by decide⟩) = true := by decide +kernel
theorem d1C_ok_022 : checkIntervalSub d1C_022 (psiDerivAtOneInt ⟨22, by decide⟩) = true := by decide +kernel
theorem d50C_ok_022 : checkIntervalSub d50C_022 (psiDerivAt1_50Int ⟨22, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_022 : checkIntervalSub gm3C_022 (gMin3Int ⟨22, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_022 : checkIntervalSub xinvC_022 (xInvSqrtTwoPiList.getD 22 (ofInt 0)) = true := by decide +kernel

def p1C_023 : Interval := { lo := 56485118994947716798, hi := 56485118995147716799 }
def d1C_023 : Interval := { lo := 1336635028102726369409, hi := 1336635028102926369410 }
def d50C_023 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_023 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_023 : Interval := { lo := 5984134206021490169099090899015, hi := 5984134206021490169099290899016 }
theorem p1C_ok_023 : checkIntervalSub p1C_023 (psiAtOneInt ⟨23, by decide⟩) = true := by decide +kernel
theorem d1C_ok_023 : checkIntervalSub d1C_023 (psiDerivAtOneInt ⟨23, by decide⟩) = true := by decide +kernel
theorem d50C_ok_023 : checkIntervalSub d50C_023 (psiDerivAt1_50Int ⟨23, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_023 : checkIntervalSub gm3C_023 (gMin3Int ⟨23, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_023 : checkIntervalSub xinvC_023 (xInvSqrtTwoPiList.getD 23 (ofInt 0)) = true := by decide +kernel

def p1C_024 : Interval := { lo := 435286249059390235130, hi := 435286249059590235131 }
def d1C_024 : Interval := { lo := 9465806426082023643345, hi := 9465806426082223643346 }
def d50C_024 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_024 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_024 : Interval := { lo := 6259554608809090135040894664242, hi := 6259554608809090135041094664243 }
theorem p1C_ok_024 : checkIntervalSub p1C_024 (psiAtOneInt ⟨24, by decide⟩) = true := by decide +kernel
theorem d1C_ok_024 : checkIntervalSub d1C_024 (psiDerivAtOneInt ⟨24, by decide⟩) = true := by decide +kernel
theorem d50C_ok_024 : checkIntervalSub d50C_024 (psiDerivAt1_50Int ⟨24, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_024 : checkIntervalSub gm3C_024 (gMin3Int ⟨24, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_024 : checkIntervalSub xinvC_024 (xInvSqrtTwoPiList.getD 24 (ofInt 0)) = true := by decide +kernel

def p1C_025 : Interval := { lo := 2669273109757284725061, hi := 2669273109757484725062 }
def d1C_025 : Interval := { lo := 53524749223129743833060, hi := 53524749223129943833061 }
def d50C_025 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_025 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_025 : Interval := { lo := 6537289468762972453637671570353, hi := 6537289468762972453637871570354 }
theorem p1C_ok_025 : checkIntervalSub p1C_025 (psiAtOneInt ⟨25, by decide⟩) = true := by decide +kernel
theorem d1C_ok_025 : checkIntervalSub d1C_025 (psiDerivAtOneInt ⟨25, by decide⟩) = true := by decide +kernel
theorem d50C_ok_025 : checkIntervalSub d50C_025 (psiDerivAt1_50Int ⟨25, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_025 : checkIntervalSub gm3C_025 (gMin3Int ⟨25, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_025 : checkIntervalSub xinvC_025 (xInvSqrtTwoPiList.getD 25 (ofInt 0)) = true := by decide +kernel

def p1C_026 : Interval := { lo := 13467279404280062012574, hi := 13467279404280262012575 }
def d1C_026 : Interval := { lo := 249798420520777680701379, hi := 249798420520777880701380 }
def d50C_026 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_026 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_026 : Interval := { lo := 6817368082809292597707838998878, hi := 6817368082809292597708038998879 }
theorem p1C_ok_026 : checkIntervalSub p1C_026 (psiAtOneInt ⟨26, by decide⟩) = true := by decide +kernel
theorem d1C_ok_026 : checkIntervalSub d1C_026 (psiDerivAtOneInt ⟨26, by decide⟩) = true := by decide +kernel
theorem d50C_ok_026 : checkIntervalSub d50C_026 (psiDerivAt1_50Int ⟨26, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_026 : checkIntervalSub gm3C_026 (gMin3Int ⟨26, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_026 : checkIntervalSub xinvC_026 (xInvSqrtTwoPiList.getD 26 (ofInt 0)) = true := by decide +kernel

def p1C_027 : Interval := { lo := 57461051805672296199710, hi := 57461051805672496199711 }
def d1C_027 : Interval := { lo := 988795198123778751573173, hi := 988795198123778951573174 }
def d50C_027 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_027 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_027 : Interval := { lo := 7099820244432276471812499371713, hi := 7099820244432276471812699371714 }
theorem p1C_ok_027 : checkIntervalSub p1C_027 (psiAtOneInt ⟨27, by decide⟩) = true := by decide +kernel
theorem d1C_ok_027 : checkIntervalSub d1C_027 (psiDerivAtOneInt ⟨27, by decide⟩) = true := by decide +kernel
theorem d50C_ok_027 : checkIntervalSub d50C_027 (psiDerivAt1_50Int ⟨27, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_027 : checkIntervalSub gm3C_027 (gMin3Int ⟨27, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_027 : checkIntervalSub xinvC_027 (xInvSqrtTwoPiList.getD 27 (ofInt 0)) = true := by decide +kernel

def p1C_028 : Interval := { lo := 212119055872377338872888, hi := 212119055872377538872889 }
def d1C_028 : Interval := { lo := 3395670368956994866560192, hi := 3395670368956995066560193 }
def d50C_028 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_028 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_028 : Interval := { lo := 7384676254239285740590390896657, hi := 7384676254239285740590590896658 }
theorem p1C_ok_028 : checkIntervalSub p1C_028 (psiAtOneInt ⟨28, by decide⟩) = true := by decide +kernel
theorem d1C_ok_028 : checkIntervalSub d1C_028 (psiDerivAtOneInt ⟨28, by decide⟩) = true := by decide +kernel
theorem d50C_ok_028 : checkIntervalSub d50C_028 (psiDerivAt1_50Int ⟨28, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_028 : checkIntervalSub gm3C_028 (gMin3Int ⟨28, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_028 : checkIntervalSub xinvC_028 (xInvSqrtTwoPiList.getD 28 (ofInt 0)) = true := by decide +kernel

def p1C_029 : Interval := { lo := 690514076508502035593029, hi := 690514076508502235593030 }
def d1C_029 : Interval := { lo := 10309683355187732237638143, hi := 10309683355187732437638144 }
def d50C_029 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_029 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_029 : Interval := { lo := 7671966930796782268075785767968, hi := 7671966930796782268075985767969 }
theorem p1C_ok_029 : checkIntervalSub p1C_029 (psiAtOneInt ⟨29, by decide⟩) = true := by decide +kernel
theorem d1C_ok_029 : checkIntervalSub d1C_029 (psiDerivAtOneInt ⟨29, by decide⟩) = true := by decide +kernel
theorem d50C_ok_029 : checkIntervalSub d50C_029 (psiDerivAt1_50Int ⟨29, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_029 : checkIntervalSub gm3C_029 (gMin3Int ⟨29, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_029 : checkIntervalSub xinvC_029 (xInvSqrtTwoPiList.getD 29 (ofInt 0)) = true := by decide +kernel

def p1C_030 : Interval := { lo := 2014220632923157278790062, hi := 2014220632923157478790063 }
def d1C_030 : Interval := { lo := 28115887801919116526500738, hi := 28115887801919116726500739 }
def d50C_030 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_030 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_030 : Interval := { lo := 7961723621745330267900111067359, hi := 7961723621745330267900311067360 }
theorem p1C_ok_030 : checkIntervalSub p1C_030 (psiAtOneInt ⟨30, by decide⟩) = true := by decide +kernel
theorem d1C_ok_030 : checkIntervalSub d1C_030 (psiDerivAtOneInt ⟨30, by decide⟩) = true := by decide +kernel
theorem d50C_ok_030 : checkIntervalSub d50C_030 (psiDerivAt1_50Int ⟨30, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_030 : checkIntervalSub gm3C_030 (gMin3Int ⟨30, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_030 : checkIntervalSub xinvC_030 (xInvSqrtTwoPiList.getD 30 (ofInt 0)) = true := by decide +kernel

def p1C_031 : Interval := { lo := 5336582195980069134732292, hi := 5336582195980069334732293 }
def d1C_031 : Interval := { lo := 69801136678899509465008145, hi := 69801136678899509665008146 }
def d50C_031 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_031 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_031 : Interval := { lo := 8253978215202055405653956412435, hi := 8253978215202055405654156412436 }
theorem p1C_ok_031 : checkIntervalSub p1C_031 (psiAtOneInt ⟨31, by decide⟩) = true := by decide +kernel
theorem d1C_ok_031 : checkIntervalSub d1C_031 (psiDerivAtOneInt ⟨31, by decide⟩) = true := by decide +kernel
theorem d50C_ok_031 : checkIntervalSub d50C_031 (psiDerivAt1_50Int ⟨31, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_031 : checkIntervalSub gm3C_031 (gMin3Int ⟨31, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_031 : checkIntervalSub xinvC_031 (xInvSqrtTwoPiList.getD 31 (ofInt 0)) = true := by decide +kernel

def p1C_032 : Interval := { lo := 12990904292215508341808963, hi := 12990904292215508541808964 }
def d1C_032 : Interval := { lo := 159558125799214409524753662, hi := 159558125799214409724753663 }
def d50C_032 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_032 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_032 : Interval := { lo := 8548763151459271670141601284308, hi := 8548763151459271670141801284309 }
theorem p1C_ok_032 : checkIntervalSub p1C_032 (psiAtOneInt ⟨32, by decide⟩) = true := by decide +kernel
theorem d1C_ok_032 : checkIntervalSub d1C_032 (psiDerivAtOneInt ⟨32, by decide⟩) = true := by decide +kernel
theorem d50C_ok_032 : checkIntervalSub d50C_032 (psiDerivAt1_50Int ⟨32, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_032 : checkIntervalSub gm3C_032 (gMin3Int ⟨32, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_032 : checkIntervalSub xinvC_032 (xInvSqrtTwoPiList.getD 32 (ofInt 0)) = true := by decide +kernel

def p1C_033 : Interval := { lo := 29343116067852929892428800, hi := 29343116067852930092428801 }
def d1C_033 : Interval := { lo := 339109420301496813269801173, hi := 339109420301496813469801174 }
def d50C_033 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_033 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_033 : Interval := { lo := 8846111434988289815190008285501, hi := 8846111434988289815190208285502 }
theorem p1C_ok_033 : checkIntervalSub p1C_033 (psiAtOneInt ⟨33, by decide⟩) = true := by decide +kernel
theorem d1C_ok_033 : checkIntervalSub d1C_033 (psiDerivAtOneInt ⟨33, by decide⟩) = true := by decide +kernel
theorem d50C_ok_033 : checkIntervalSub d50C_033 (psiDerivAt1_50Int ⟨33, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_033 : checkIntervalSub gm3C_033 (gMin3Int ⟨33, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_033 : checkIntervalSub xinvC_033 (xInvSqrtTwoPiList.getD 33 (ofInt 0)) = true := by decide +kernel

def p1C_034 : Interval := { lo := 62019774240990356783241053, hi := 62019774240990356983241054 }
def d1C_034 : Interval := { lo := 675684871428250189482149174, hi := 675684871428250189682149175 }
def d50C_034 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_034 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_034 : Interval := { lo := 9146056646757736066308707050897, hi := 9146056646757736066308907050898 }
theorem p1C_ok_034 : checkIntervalSub p1C_034 (psiAtOneInt ⟨34, by decide⟩) = true := by decide +kernel
theorem d1C_ok_034 : checkIntervalSub d1C_034 (psiDerivAtOneInt ⟨34, by decide⟩) = true := by decide +kernel
theorem d50C_ok_034 : checkIntervalSub d50C_034 (psiDerivAt1_50Int ⟨34, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_034 : checkIntervalSub gm3C_034 (gMin3Int ⟨34, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_034 : checkIntervalSub xinvC_034 (xInvSqrtTwoPiList.getD 34 (ofInt 0)) = true := by decide +kernel

def p1C_035 : Interval := { lo := 123558657700991617504261699, hi := 123558657700991617704261700 }
def d1C_035 : Interval := { lo := 1271306488080684172470561111, hi := 1271306488080684172670561112 }
def d50C_035 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_035 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_035 : Interval := { lo := 9448632956876037109103885630024, hi := 9448632956876037109104085630025 }
theorem p1C_ok_035 : checkIntervalSub p1C_035 (psiAtOneInt ⟨35, by decide⟩) = true := by decide +kernel
theorem d1C_ok_035 : checkIntervalSub d1C_035 (psiDerivAtOneInt ⟨35, by decide⟩) = true := by decide +kernel
theorem d50C_ok_035 : checkIntervalSub d50C_035 (psiDerivAt1_50Int ⟨35, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_035 : checkIntervalSub gm3C_035 (gMin3Int ⟨35, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_035 : checkIntervalSub xinvC_035 (xInvSqrtTwoPiList.getD 35 (ofInt 0)) = true := by decide +kernel

def p1C_036 : Interval := { lo := 233492941478854256354229935, hi := 233492941478854256554229936 }
def d1C_036 : Interval := { lo := 2272774796951717651931833897, hi := 2272774796951717652131833898 }
def d50C_036 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_036 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_036 : Interval := { lo := 9753875137568067676505189130554, hi := 9753875137568067676505389130555 }
theorem p1C_ok_036 : checkIntervalSub p1C_036 (psiAtOneInt ⟨36, by decide⟩) = true := by decide +kernel
theorem d1C_ok_036 : checkIntervalSub d1C_036 (psiDerivAtOneInt ⟨36, by decide⟩) = true := by decide +kernel
theorem d50C_ok_036 : checkIntervalSub d50C_036 (psiDerivAt1_50Int ⟨36, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_036 : checkIntervalSub gm3C_036 (gMin3Int ⟨36, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_036 : checkIntervalSub xinvC_036 (xInvSqrtTwoPiList.getD 36 (ofInt 0)) = true := by decide +kernel

def p1C_037 : Interval := { lo := 420836374985860969469980935, hi := 420836374985860969669980936 }
def d1C_037 : Interval := { lo := 3881565313131031569829366420, hi := 3881565313131031570029366421 }
def d50C_037 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_037 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_037 : Interval := { lo := 10061818576496310903794999741707, hi := 10061818576496310903795199741708 }
theorem p1C_ok_037 : checkIntervalSub p1C_037 (psiAtOneInt ⟨37, by decide⟩) = true := by decide +kernel
theorem d1C_ok_037 : checkIntervalSub d1C_037 (psiDerivAtOneInt ⟨37, by decide⟩) = true := by decide +kernel
theorem d50C_ok_037 : checkIntervalSub d50C_037 (psiDerivAt1_50Int ⟨37, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_037 : checkIntervalSub gm3C_037 (gMin3Int ⟨37, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_037 : checkIntervalSub xinvC_037 (xInvSqrtTwoPiList.getD 37 (ofInt 0)) = true := by decide +kernel

def p1C_038 : Interval := { lo := 726892888303847815818067766, hi := 726892888303847816018067767 }
def d1C_038 : Interval := { lo := 6362768489041897659357563746, hi := 6362768489041897659557563747 }
def d50C_038 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_038 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_038 : Interval := { lo := 10372499290437249626438497558293, hi := 10372499290437249626438697558294 }
theorem p1C_ok_038 : checkIntervalSub p1C_038 (psiAtOneInt ⟨38, by decide⟩) = true := by decide +kernel
theorem d1C_ok_038 : checkIntervalSub d1C_038 (psiDerivAtOneInt ⟨38, by decide⟩) = true := by decide +kernel
theorem d50C_ok_038 : checkIntervalSub d50C_038 (psiDerivAt1_50Int ⟨38, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_038 : checkIntervalSub gm3C_038 (gMin3Int ⟨38, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_038 : checkIntervalSub xinvC_038 (xInvSqrtTwoPiList.getD 38 (ofInt 0)) = true := by decide +kernel

def p1C_039 : Interval := { lo := 1208276309721272780749077192, hi := 1208276309721272780949077193 }
def d1C_039 : Interval := { lo := 10052250635293665008984404202, hi := 10052250635293665009184404203 }
def d50C_039 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_039 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_039 : Interval := { lo := 10685953939324089587677026605385, hi := 10685953939324089587677226605386 }
theorem p1C_ok_039 : checkIntervalSub p1C_039 (psiAtOneInt ⟨39, by decide⟩) = true := by decide +kernel
theorem d1C_ok_039 : checkIntervalSub d1C_039 (psiDerivAtOneInt ⟨39, by decide⟩) = true := by decide +kernel
theorem d50C_ok_039 : checkIntervalSub d50C_039 (psiDerivAt1_50Int ⟨39, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_039 : checkIntervalSub gm3C_039 (gMin3Int ⟨39, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_039 : checkIntervalSub xinvC_039 (xInvSqrtTwoPiList.getD 39 (ofInt 0)) = true := by decide +kernel

def p1C_040 : Interval := { lo := 1939999532490719868286091525, hi := 1939999532490719868486091526 }
def d1C_040 : Interval := { lo := 15361361692353572723418824229, hi := 15361361692353572723618824230 }
def d50C_040 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_040 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_040 : Interval := { lo := 11002219840667313763814555912988, hi := 11002219840667313763814755912989 }
theorem p1C_ok_040 : checkIntervalSub p1C_040 (psiAtOneInt ⟨40, by decide⟩) = true := by decide +kernel
theorem d1C_ok_040 : checkIntervalSub d1C_040 (psiDerivAtOneInt ⟨40, by decide⟩) = true := by decide +kernel
theorem d50C_ok_040 : checkIntervalSub d50C_040 (psiDerivAt1_50Int ⟨40, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_040 : checkIntervalSub gm3C_040 (gMin3Int ⟨40, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_040 : checkIntervalSub xinvC_040 (xInvSqrtTwoPiList.getD 40 (ofInt 0)) = true := by decide +kernel

def p1C_041 : Interval := { lo := 3018480317968188683909363143, hi := 3018480317968188684109363144 }
def d1C_041 : Interval := { lo := 22778736615696293448946185868, hi := 22778736615696293449146185869 }
def d50C_041 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_041 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_041 : Interval := { lo := 11321334984364981400998369268408, hi := 11321334984364981400998569268409 }
theorem p1C_ok_041 : checkIntervalSub p1C_041 (psiAtOneInt ⟨41, by decide⟩) = true := by decide +kernel
theorem d1C_ok_041 : checkIntervalSub d1C_041 (psiDerivAtOneInt ⟨41, by decide⟩) = true := by decide +kernel
theorem d50C_ok_041 : checkIntervalSub d50C_041 (psiDerivAt1_50Int ⟨41, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_041 : checkIntervalSub gm3C_041 (gMin3Int ⟨41, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_041 : checkIntervalSub xinvC_041 (xInvSqrtTwoPiList.getD 41 (ofInt 0)) = true := by decide +kernel

def p1C_042 : Interval := { lo := 4564313317332806868322937482, hi := 4564313317332806868522937483 }
def d1C_042 : Interval := { lo := 32868991839209318498994518614, hi := 32868991839209318499194518615 }
def d50C_042 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_042 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_042 : Interval := { lo := 11643338047915116618609185459623, hi := 11643338047915116618609385459624 }
theorem p1C_ok_042 : checkIntervalSub p1C_042 (psiAtOneInt ⟨42, by decide⟩) = true := by decide +kernel
theorem d1C_ok_042 : checkIntervalSub d1C_042 (psiDerivAtOneInt ⟨42, by decide⟩) = true := by decide +kernel
theorem d50C_ok_042 : checkIntervalSub d50C_042 (psiDerivAt1_50Int ⟨42, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_042 : checkIntervalSub gm3C_042 (gMin3Int ⟨42, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_042 : checkIntervalSub xinvC_042 (xInvSqrtTwoPiList.getD 42 (ofInt 0)) = true := by decide +kernel

def p1C_043 : Interval := { lo := 6724673138098875105014475045, hi := 6724673138098875105214475046 }
def d1C_043 : Interval := { lo := 46268369888733185858815571392, hi := 46268369888733185859015571393 }
def d50C_043 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_043 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_043 : Interval := { lo := 11968268412042980338198281798031, hi := 11968268412042980338198481798032 }
theorem p1C_ok_043 : checkIntervalSub p1C_043 (psiAtOneInt ⟨43, by decide⟩) = true := by decide +kernel
theorem d1C_ok_043 : checkIntervalSub d1C_043 (psiDerivAtOneInt ⟨43, by decide⟩) = true := by decide +kernel
theorem d50C_ok_043 : checkIntervalSub d50C_043 (psiDerivAt1_50Int ⟨43, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_043 : checkIntervalSub gm3C_043 (gMin3Int ⟨43, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_043 : checkIntervalSub xinvC_043 (xInvSqrtTwoPiList.getD 43 (ofInt 0)) = true := by decide +kernel

def p1C_044 : Interval := { lo := 9675238309320529000542168815, hi := 9675238309320529000742168816 }
def d1C_044 : Interval := { lo := 63677604514782739996489459996, hi := 63677604514782739996689459997 }
def d50C_044 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_044 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_044 : Interval := { lo := 12296166176756486648833853902087, hi := 12296166176756486648834053902088 }
theorem p1C_ok_044 : checkIntervalSub p1C_044 (psiAtOneInt ⟨44, by decide⟩) = true := by decide +kernel
theorem d1C_ok_044 : checkIntervalSub d1C_044 (psiDerivAtOneInt ⟨44, by decide⟩) = true := by decide +kernel
theorem d50C_ok_044 : checkIntervalSub d50C_044 (psiDerivAt1_50Int ⟨44, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_044 : checkIntervalSub gm3C_044 (gMin3Int ⟨44, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_044 : checkIntervalSub xinvC_044 (xInvSqrtTwoPiList.getD 44 (ofInt 0)) = true := by decide +kernel

def p1C_045 : Interval := { lo := 13621557117736546063005145064, hi := 13621557117736546063205145065 }
def d1C_045 : Interval := { lo := 85852446953573876012169775791, hi := 85852446953573876012369775792 }
def d50C_045 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_045 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_045 : Interval := { lo := 12627072177843511365989018410767, hi := 12627072177843511365989218410768 }
theorem p1C_ok_045 : checkIntervalSub p1C_045 (psiAtOneInt ⟨45, by decide⟩) = true := by decide +kernel
theorem d1C_ok_045 : checkIntervalSub d1C_045 (psiDerivAtOneInt ⟨45, by decide⟩) = true := by decide +kernel
theorem d50C_ok_045 : checkIntervalSub d50C_045 (psiDerivAt1_50Int ⟨45, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_045 : checkIntervalSub gm3C_045 (gMin3Int ⟨45, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_045 : checkIntervalSub xinvC_045 (xInvSqrtTwoPiList.getD 45 (ofInt 0)) = true := by decide +kernel

def p1C_046 : Interval := { lo := 18799809818576696184005451258, hi := 18799809818576696184205451259 }
def d1C_046 : Interval := { lo := 113592402922465686324256583548, hi := 113592402922465686324456583549 }
def d50C_046 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_046 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_046 : Interval := { lo := 12961028003825347370859898721370, hi := 12961028003825347370860098721371 }
theorem p1C_ok_046 : checkIntervalSub p1C_046 (psiAtOneInt ⟨46, by decide⟩) = true := by decide +kernel
theorem d1C_ok_046 : checkIntervalSub d1C_046 (psiDerivAtOneInt ⟨46, by decide⟩) = true := by decide +kernel
theorem d50C_ok_046 : checkIntervalSub d50C_046 (psiDerivAt1_50Int ⟨46, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_046 : checkIntervalSub gm3C_046 (gMin3Int ⟨46, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_046 : checkIntervalSub xinvC_046 (xInvSqrtTwoPiList.getD 46 (ofInt 0)) = true := by decide +kernel

def p1C_047 : Interval := { lo := 25476954469848239709693892889, hi := 25476954469848239709893892890 }
def d1C_047 : Interval := { lo := 147728280397933572519978423204, hi := 147728280397933572520178423205 }
def d50C_047 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_047 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_047 : Interval := { lo := 13298076013381089264664768664479, hi := 13298076013381089264664968664480 }
theorem p1C_ok_047 : checkIntervalSub p1C_047 (psiAtOneInt ⟨47, by decide⟩) = true := by decide +kernel
theorem d1C_ok_047 : checkIntervalSub d1C_047 (psiDerivAtOneInt ⟨47, by decide⟩) = true := by decide +kernel
theorem d50C_ok_047 : checkIntervalSub d50C_047 (psiDerivAt1_50Int ⟨47, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_047 : checkIntervalSub gm3C_047 (gMin3Int ⟨47, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_047 : checkIntervalSub xinvC_047 (xInvSqrtTwoPiList.getD 47 (ofInt 0)) = true := by decide +kernel

def p1C_048 : Interval := { lo := 33950273139189831815453031380, hi := 33950273139189831815653031381 }
def d1C_048 : Interval := { lo := 189109147130260519387064045758, hi := 189109147130260519387264045759 }
def d50C_048 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_048 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_048 : Interval := { lo := 13638259353258279920272474607059, hi := 13638259353258279920272674607060 }
theorem p1C_ok_048 : checkIntervalSub p1C_048 (psiAtOneInt ⟨48, by decide⟩) = true := by decide +kernel
theorem d1C_ok_048 : checkIntervalSub d1C_048 (psiDerivAtOneInt ⟨48, by decide⟩) = true := by decide +kernel
theorem d50C_ok_048 : checkIntervalSub d50C_048 (psiDerivAt1_50Int ⟨48, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_048 : checkIntervalSub gm3C_048 (gMin3Int ⟨48, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_048 : checkIntervalSub xinvC_048 (xInvSqrtTwoPiList.getD 48 (ofInt 0)) = true := by decide +kernel

def p1C_049 : Interval := { lo := 44546359857970158497245779036, hi := 44546359857970158497445779037 }
def d1C_049 : Interval := { lo := 238589254905423658791943335312, hi := 238589254905423658792143335313 }
def d50C_049 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_049 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_049 : Interval := { lo := 13981621976685724694156888081812, hi := 13981621976685724694157088081813 }
theorem p1C_ok_049 : checkIntervalSub p1C_049 (psiAtOneInt ⟨49, by decide⟩) = true := by decide +kernel
theorem d1C_ok_049 : checkIntervalSub d1C_049 (psiDerivAtOneInt ⟨49, by decide⟩) = true := by decide +kernel
theorem d50C_ok_049 : checkIntervalSub d50C_049 (psiDerivAt1_50Int ⟨49, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_049 : checkIntervalSub gm3C_049 (gMin3Int ⟨49, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_049 : checkIntervalSub xinvC_049 (xInvSqrtTwoPiList.getD 49 (ofInt 0)) = true := by decide +kernel

def p1C_050 : Interval := { lo := 57619610604278198602278512839, hi := 57619610604278198602478512840 }
def d1C_050 : Interval := { lo := 297015416811601566385105325592, hi := 297015416811601566385305325593 }
def d50C_050 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_050 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_050 : Interval := { lo := 14328208662304976461223314828629, hi := 14328208662304976461223514828630 }
theorem p1C_ok_050 : checkIntervalSub p1C_050 (psiAtOneInt ⟨50, by decide⟩) = true := by decide +kernel
theorem d1C_ok_050 : checkIntervalSub d1C_050 (psiDerivAtOneInt ⟨50, by decide⟩) = true := by decide +kernel
theorem d50C_ok_050 : checkIntervalSub d50C_050 (psiDerivAt1_50Int ⟨50, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_050 : checkIntervalSub gm3C_050 (gMin3Int ⟨50, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_050 : checkIntervalSub xinvC_050 (xInvSqrtTwoPiList.getD 50 (ofInt 0)) = true := by decide +kernel

def p1C_051 : Interval := { lo := 73550288603414059448912935971, hi := 73550288603414059449112935972 }
def d1C_051 : Interval := { lo := 365215235863893346152693919226, hi := 365215235863893346152893919227 }
def d50C_051 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_051 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_051 : Interval := { lo := 14678065033637617395903575790038, hi := 14678065033637617395903775790039 }
theorem p1C_ok_051 : checkIntervalSub p1C_051 (psiAtOneInt ⟨51, by decide⟩) = true := by decide +kernel
theorem d1C_ok_051 : checkIntervalSub d1C_051 (psiDerivAtOneInt ⟨51, by decide⟩) = true := by decide +kernel
theorem d50C_ok_051 : checkIntervalSub d50C_051 (psiDerivAt1_50Int ⟨51, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_051 : checkIntervalSub gm3C_051 (gMin3Int ⟨51, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_051 : checkIntervalSub xinvC_051 (xInvSqrtTwoPiList.getD 51 (ofInt 0)) = true := by decide +kernel

def p1C_052 : Interval := { lo := 92742245662123558524955508649, hi := 92742245662123558525155508650 }
def d1C_052 : Interval := { lo := 443986488444891692201330552935, hi := 443986488444891692201530552936 }
def d50C_052 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_052 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_052 : Interval := { lo := 15031237579106112747026303679992, hi := 15031237579106112747026503679993 }
theorem p1C_ok_052 : checkIntervalSub p1C_052 (psiAtOneInt ⟨52, by decide⟩) = true := by decide +kernel
theorem d1C_ok_052 : checkIntervalSub d1C_052 (psiDerivAtOneInt ⟨52, by decide⟩) = true := by decide +kernel
theorem d50C_ok_052 : checkIntervalSub d50C_052 (psiDerivAt1_50Int ⟨52, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_052 : checkIntervalSub gm3C_052 (gMin3Int ⟨52, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_052 : checkIntervalSub xinvC_052 (xInvSqrtTwoPiList.getD 52 (ofInt 0)) = true := by decide +kernel

def p1C_053 : Interval := { lo := 115620382758946833789256333824, hi := 115620382758946833789456333825 }
def d1C_053 : Interval := { lo := 534087872217800674442990755123, hi := 534087872217800674443190755124 }
def d50C_053 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_053 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_053 : Interval := { lo := 15387773672626689006254962311754, hi := 15387773672626689006255162311755 }
theorem p1C_ok_053 : checkIntervalSub p1C_053 (psiAtOneInt ⟨53, by decide⟩) = true := by decide +kernel
theorem d1C_ok_053 : checkIntervalSub d1C_053 (psiDerivAtOneInt ⟨53, by decide⟩) = true := by decide +kernel
theorem d50C_ok_053 : checkIntervalSub d50C_053 (psiDerivAt1_50Int ⟨53, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_053 : checkIntervalSub gm3C_053 (gMin3Int ⟨53, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_053 : checkIntervalSub xinvC_053 (xInvSqrtTwoPiList.getD 53 (ofInt 0)) = true := by decide +kernel

def p1C_054 : Interval := { lo := 142627931544370979463731604385, hi := 142627931544370979463931604386 }
def d1C_054 : Interval := { lo := 636231241328249462138239532197, hi := 636231241328249462138439532198 }
def d50C_054 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_054 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_054 : Interval := { lo := 15747721594793395181839876050041, hi := 15747721594793395181840076050042 }
theorem p1C_ok_054 : checkIntervalSub p1C_054 (psiAtOneInt ⟨54, by decide⟩) = true := by decide +kernel
theorem d1C_ok_054 : checkIntervalSub d1C_054 (psiDerivAtOneInt ⟨54, by decide⟩) = true := by decide +kernel
theorem d50C_ok_054 : checkIntervalSub d50C_054 (psiDerivAt1_50Int ⟨54, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_054 : checkIntervalSub gm3C_054 (gMin3Int ⟨54, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_054 : checkIntervalSub xinvC_054 (xInvSqrtTwoPiList.getD 54 (ofInt 0)) = true := by decide +kernel

def p1C_055 : Interval := { lo := 174223633676005269686243016741, hi := 174223633676005269686443016742 }
def d1C_055 : Interval := { lo := 751075375610719741995709143760, hi := 751075375610719741995909143761 }
def d50C_055 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_055 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_055 : Interval := { lo := 16111130554673242762959260112734, hi := 16111130554673242762959460112735 }
theorem p1C_ok_055 : checkIntervalSub p1C_055 (psiAtOneInt ⟨55, by decide⟩) = true := by decide +kernel
theorem d1C_ok_055 : checkIntervalSub d1C_055 (psiDerivAtOneInt ⟨55, by decide⟩) = true := by decide +kernel
theorem d50C_ok_055 : checkIntervalSub d50C_055 (psiDerivAt1_50Int ⟨55, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_055 : checkIntervalSub gm3C_055 (gMin3Int ⟨55, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_055 : checkIntervalSub xinvC_055 (xInvSqrtTwoPiList.getD 55 (ofInt 0)) = true := by decide +kernel

def p1C_056 : Interval := { lo := 210878887919669205623305981858, hi := 210878887919669205623505981859 }
def d1C_056 : Interval := { lo := 879221267151999417606687848855, hi := 879221267151999417606887848856 }
def d50C_056 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_056 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_056 : Interval := { lo := 16478050712233088871432454649463, hi := 16478050712233088871432654649464 }
theorem p1C_ok_056 : checkIntervalSub p1C_056 (psiAtOneInt ⟨56, by decide⟩) = true := by decide +kernel
theorem d1C_ok_056 : checkIntervalSub d1C_056 (psiDerivAtOneInt ⟨56, by decide⟩) = true := by decide +kernel
theorem d50C_ok_056 : checkIntervalSub d50C_056 (psiDerivAt1_50Int ⟨56, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_056 : checkIntervalSub gm3C_056 (gMin3Int ⟨56, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_056 : checkIntervalSub xinvC_056 (xInvSqrtTwoPiList.getD 56 (ofInt 0)) = true := by decide +kernel

def p1C_057 : Interval := { lo := 253074926500191634581797489736, hi := 253074926500191634581997489737 }
def d1C_057 : Interval := { lo := 1021208857523858097892686833634, hi := 1021208857523858097892886833635 }
def d50C_057 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_057 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_057 : Interval := { lo := 16848533201419729602318010298199, hi := 16848533201419729602318210298200 }
theorem p1C_ok_057 : checkIntervalSub p1C_057 (psiAtOneInt ⟨57, by decide⟩) = true := by decide +kernel
theorem d1C_ok_057 : checkIntervalSub d1C_057 (psiDerivAtOneInt ⟨57, by decide⟩) = true := by decide +kernel
theorem d50C_ok_057 : checkIntervalSub d50C_057 (psiDerivAt1_50Int ⟨57, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_057 : checkIntervalSub gm3C_057 (gMin3Int ⟨57, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_057 : checkIntervalSub xinvC_057 (xInvSqrtTwoPiList.getD 57 (ofInt 0)) = true := by decide +kernel

def p1C_058 : Interval := { lo := 301300072983686668661529901924, hi := 301300072983686668661729901925 }
def d1C_058 : Interval := { lo := 1177515121836057807125978333585, hi := 1177515121836057807126178333586 }
def d50C_058 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_058 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_058 : Interval := { lo := 17222630153915508291553668928874, hi := 17222630153915508291553868928875 }
theorem p1C_ok_058 : checkIntervalSub p1C_058 (psiAtOneInt ⟨58, by decide⟩) = true := by decide +kernel
theorem d1C_ok_058 : checkIntervalSub d1C_058 (psiDerivAtOneInt ⟨58, by decide⟩) = true := by decide +kernel
theorem d50C_ok_058 : checkIntervalSub d50C_058 (psiDerivAt1_50Int ⟨58, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_058 : checkIntervalSub gm3C_058 (gMin3Int ⟨58, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_058 : checkIntervalSub xinvC_058 (xInvSqrtTwoPiList.getD 58 (ofInt 0)) = true := by decide +kernel

def p1C_059 : Interval := { lo := 356047124584108098171478623535, hi := 356047124584108098171678623536 }
def d1C_059 : Interval := { lo := 1348553370347888568576756891405, hi := 1348553370347888568576956891406 }
def d50C_059 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_059 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_059 : Interval := { lo := 17600394723592618144409284997105, hi := 17600394723592618144409484997106 }
theorem p1C_ok_059 : checkIntervalSub p1C_059 (psiAtOneInt ⟨59, by decide⟩) = true := by decide +kernel
theorem d1C_ok_059 : checkIntervalSub d1C_059 (psiDerivAtOneInt ⟨59, by decide⟩) = true := by decide +kernel
theorem d50C_ok_059 : checkIntervalSub d50C_059 (psiDerivAt1_50Int ⟨59, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_059 : checkIntervalSub gm3C_059 (gMin3Int ⟨59, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_059 : checkIntervalSub xinvC_059 (xInvSqrtTwoPiList.getD 59 (ofInt 0)) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.PsiCache_00

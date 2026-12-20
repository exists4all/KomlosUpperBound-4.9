import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_00

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_000 : Interval := { lo := 111637752973647029168064863295183, hi := 111637752973647029170064863295184 }
def colGamma_000 : Interval := { lo := 42177839951822208986613112120971, hi := 42177839951822208988613112120972 }
theorem col_ok_000 : checkPairSub (colBeta_000, colGamma_000) (evalCol 0 speedList eList) = true := by decide +kernel

def colBeta_001 : Interval := { lo := 111637752855449785422710075218990, hi := 111637752855449785424710075218991 }
def colGamma_001 : Interval := { lo := 42177839812026972091265839979028, hi := 42177839812026972093265839979029 }
theorem col_ok_001 : checkPairSub (colBeta_001, colGamma_001) (evalCol 1 speedList eList) = true := by decide +kernel

def colBeta_002 : Interval := { lo := 111637752796310955111364044155650, hi := 111637752796310955113364044155651 }
def colGamma_002 : Interval := { lo := 42177839742145119541029720490120, hi := 42177839742145119543029720490121 }
theorem col_ok_002 : checkPairSub (colBeta_002, colGamma_002) (evalCol 2 speedList eList) = true := by decide +kernel

def colBeta_003 : Interval := { lo := 111637752602460247406349046211755, hi := 111637752602460247408349046211756 }
def colGamma_003 : Interval := { lo := 42177839670848182854581272209200, hi := 42177839670848182856581272209201 }
theorem col_ok_003 : checkPairSub (colBeta_003, colGamma_003) (evalCol 3 speedList eList) = true := by decide +kernel

def colBeta_004 : Interval := { lo := 111637752602460247406349046211755, hi := 111637752602460247408349046211756 }
def colGamma_004 : Interval := { lo := 42177839670848182854581272209200, hi := 42177839670848182856581272209201 }
theorem col_ok_004 : checkPairSub (colBeta_004, colGamma_004) (evalCol 4 speedList eList) = true := by decide +kernel

def colBeta_005 : Interval := { lo := 111637752602460247406349046211755, hi := 111637752602460247408349046211756 }
def colGamma_005 : Interval := { lo := 42177839670848182854581272209200, hi := 42177839670848182856581272209201 }
theorem col_ok_005 : checkPairSub (colBeta_005, colGamma_005) (evalCol 5 speedList eList) = true := by decide +kernel

def colBeta_006 : Interval := { lo := 111637752602460247406349046211755, hi := 111637752602460247408349046211756 }
def colGamma_006 : Interval := { lo := 42177839670848182854581272209200, hi := 42177839670848182856581272209201 }
theorem col_ok_006 : checkPairSub (colBeta_006, colGamma_006) (evalCol 6 speedList eList) = true := by decide +kernel

def colBeta_007 : Interval := { lo := 111637752309028494299355015255675, hi := 111637752309028494301355015255676 }
def colGamma_007 : Interval := { lo := 42177839572849020033606940512152, hi := 42177839572849020035606940512153 }
theorem col_ok_007 : checkPairSub (colBeta_007, colGamma_007) (evalCol 7 speedList eList) = true := by decide +kernel

def colBeta_008 : Interval := { lo := 111637751717992004835079837039614, hi := 111637751717992004837079837039615 }
def colGamma_008 : Interval := { lo := 42177839368616001553156396554560, hi := 42177839368616001555156396554561 }
theorem col_ok_008 : checkPairSub (colBeta_008, colGamma_008) (evalCol 8 speedList eList) = true := by decide +kernel

def colBeta_009 : Interval := { lo := 111637751689149556102740534781894, hi := 111637751689149556104740534781895 }
def colGamma_009 : Interval := { lo := 42177839296371572110634598426668, hi := 42177839296371572112634598426669 }
theorem col_ok_009 : checkPairSub (colBeta_009, colGamma_009) (evalCol 9 speedList eList) = true := by decide +kernel

def colBeta_010 : Interval := { lo := 111637751685598025606860511586354, hi := 111637751685598025608860511586355 }
def colGamma_010 : Interval := { lo := 42177839221701262440777508946319, hi := 42177839221701262442777508946320 }
theorem col_ok_010 : checkPairSub (colBeta_010, colGamma_010) (evalCol 10 speedList eList) = true := by decide +kernel

def colBeta_011 : Interval := { lo := 111637751668633980614125455456927, hi := 111637751668633980616125455456928 }
def colGamma_011 : Interval := { lo := 42177839148200054999647953713135, hi := 42177839148200055001647953713136 }
theorem col_ok_011 : checkPairSub (colBeta_011, colGamma_011) (evalCol 11 speedList eList) = true := by decide +kernel

def colBeta_012 : Interval := { lo := 111637751376721198171462222063383, hi := 111637751376721198173462222063384 }
def colGamma_012 : Interval := { lo := 42177839051859798839291764617526, hi := 42177839051859798841291764617527 }
theorem col_ok_012 : checkPairSub (colBeta_012, colGamma_012) (evalCol 12 speedList eList) = true := by decide +kernel

def colBeta_013 : Interval := { lo := 111637751079865892413673718640097, hi := 111637751079865892415673718640098 }
def colGamma_013 : Interval := { lo := 42177838948402153051131175481742, hi := 42177838948402153053131175481743 }
theorem col_ok_013 : checkPairSub (colBeta_013, colGamma_013) (evalCol 13 speedList eList) = true := by decide +kernel

def colBeta_014 : Interval := { lo := 111637751079865892413673718640097, hi := 111637751079865892415673718640098 }
def colGamma_014 : Interval := { lo := 42177838948402153051131175481742, hi := 42177838948402153053131175481743 }
theorem col_ok_014 : checkPairSub (colBeta_014, colGamma_014) (evalCol 14 speedList eList) = true := by decide +kernel

def colBeta_015 : Interval := { lo := 111637751051023444375658828667023, hi := 111637751051023444377658828667024 }
def colGamma_015 : Interval := { lo := 42177838876157726412788091624793, hi := 42177838876157726414788091624794 }
theorem col_ok_015 : checkPairSub (colBeta_015, colGamma_015) (evalCol 15 speedList eList) = true := by decide +kernel

def colBeta_016 : Interval := { lo := 111637751051023444375658828667023, hi := 111637751051023444377658828667024 }
def colGamma_016 : Interval := { lo := 42177838876157726412788091624793, hi := 42177838876157726414788091624794 }
theorem col_ok_016 : checkPairSub (colBeta_016, colGamma_016) (evalCol 16 speedList eList) = true := by decide +kernel

def colBeta_017 : Interval := { lo := 111637750903401822702584812842562, hi := 111637750903401822704584812842563 }
def colGamma_017 : Interval := { lo := 42177838807323753076498855739365, hi := 42177838807323753078498855739366 }
theorem col_ok_017 : checkPairSub (colBeta_017, colGamma_017) (evalCol 17 speedList eList) = true := by decide +kernel

def colBeta_018 : Interval := { lo := 111637750608197792630444402556398, hi := 111637750608197792632444402556399 }
def colGamma_018 : Interval := { lo := 42177838669643171185159640812839, hi := 42177838669643171187159640812840 }
theorem col_ok_018 : checkPairSub (colBeta_018, colGamma_018) (evalCol 18 speedList eList) = true := by decide +kernel

def colBeta_019 : Interval := { lo := 111637749408196277976390320167816, hi := 111637749408196277978390320167817 }
def colGamma_019 : Interval := { lo := 42177838091056676716558439456072, hi := 42177838091056676718558439456073 }
theorem col_ok_019 : checkPairSub (colBeta_019, colGamma_019) (evalCol 19 speedList eList) = true := by decide +kernel

def colBeta_020 : Interval := { lo := 111637748915958941412556358609829, hi := 111637748915958941414556358609830 }
def colGamma_020 : Interval := { lo := 42177837845261859448233232018304, hi := 42177837845261859450233232018305 }
theorem col_ok_020 : checkPairSub (colBeta_020, colGamma_020) (evalCol 20 speedList eList) = true := by decide +kernel

def colBeta_021 : Interval := { lo := 111637748522136498967863975011384, hi := 111637748522136498969863975011385 }
def colGamma_021 : Interval := { lo := 42177837627699495318469031208549, hi := 42177837627699495320469031208550 }
theorem col_ok_021 : checkPairSub (colBeta_021, colGamma_021) (evalCol 21 speedList eList) = true := by decide +kernel

def colBeta_022 : Interval := { lo := 111637747569589935071680191839268, hi := 111637747569589935073680191839269 }
def colGamma_022 : Interval := { lo := 42177837263817470076606467897067, hi := 42177837263817470078606467897068 }
theorem col_ok_022 : checkPairSub (colBeta_022, colGamma_022) (evalCol 22 speedList eList) = true := by decide +kernel

def colBeta_023 : Interval := { lo := 111637746482576085733865964983347, hi := 111637746482576085735865964983348 }
def colGamma_023 : Interval := { lo := 42177836825046772442304481787354, hi := 42177836825046772444304481787355 }
theorem col_ok_023 : checkPairSub (colBeta_023, colGamma_023) (evalCol 23 speedList eList) = true := by decide +kernel

def colBeta_024 : Interval := { lo := 111637745199698704472846969633089, hi := 111637745199698704474846969633090 }
def colGamma_024 : Interval := { lo := 42177836115097828660161514686262, hi := 42177836115097828662161514686263 }
theorem col_ok_024 : checkPairSub (colBeta_024, colGamma_024) (evalCol 24 speedList eList) = true := by decide +kernel

def colBeta_025 : Interval := { lo := 111637739443948443362122854646493, hi := 111637739443948443364122854646494 }
def colGamma_025 : Interval := { lo := 42177832376719761934200645685771, hi := 42177832376719761936200645685772 }
theorem col_ok_025 : checkPairSub (colBeta_025, colGamma_025) (evalCol 25 speedList eList) = true := by decide +kernel

def colBeta_026 : Interval := { lo := 111637713318914379108556020292216, hi := 111637713318914379110556020292217 }
def colGamma_026 : Interval := { lo := 42177812965076117653356431117751, hi := 42177812965076117655356431117752 }
theorem col_ok_026 : checkPairSub (colBeta_026, colGamma_026) (evalCol 26 speedList eList) = true := by decide +kernel

def colBeta_027 : Interval := { lo := 111637605615253465941572697338314, hi := 111637605615253465943572697338315 }
def colGamma_027 : Interval := { lo := 42177734098755730786093549810573, hi := 42177734098755730788093549810574 }
theorem col_ok_027 : checkPairSub (colBeta_027, colGamma_027) (evalCol 27 speedList eList) = true := by decide +kernel

def colBeta_028 : Interval := { lo := 111637251206086292636762590551313, hi := 111637251206086292638762590551314 }
def colGamma_028 : Interval := { lo := 42177467327708336733468360713295, hi := 42177467327708336735468360713296 }
theorem col_ok_028 : checkPairSub (colBeta_028, colGamma_028) (evalCol 28 speedList eList) = true := by decide +kernel

def colBeta_029 : Interval := { lo := 111636215324961694644231425930485, hi := 111636215324961694646231425930486 }
def colGamma_029 : Interval := { lo := 42176691757221409256876393907607, hi := 42176691757221409258876393907608 }
theorem col_ok_029 : checkPairSub (colBeta_029, colGamma_029) (evalCol 29 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_00

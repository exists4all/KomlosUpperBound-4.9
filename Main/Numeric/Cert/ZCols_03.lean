import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_03

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_090 : Interval := { lo := 29758359313893891876805720371069, hi := 29758359313893891878805720371070 }
def colGamma_090 : Interval := { lo := 12770557853023038948149437514992, hi := 12770557853023038950149437514993 }
theorem col_ok_090 : checkPairSub (colBeta_090, colGamma_090) (evalCol 90 speedList eList) = true := by decide +kernel

def colBeta_091 : Interval := { lo := 28880480983773697098151845449531, hi := 28880480983773697100151845449532 }
def colGamma_091 : Interval := { lo := 12419443579783843531211699811541, hi := 12419443579783843533211699811542 }
theorem col_ok_091 : checkPairSub (colBeta_091, colGamma_091) (evalCol 91 speedList eList) = true := by decide +kernel

def colBeta_092 : Interval := { lo := 28029171360878994240810603877918, hi := 28029171360878994242810603877919 }
def colGamma_092 : Interval := { lo := 12077357303216142402811159409809, hi := 12077357303216142404811159409810 }
theorem col_ok_092 : checkPairSub (colBeta_092, colGamma_092) (evalCol 92 speedList eList) = true := by decide +kernel

def colBeta_093 : Interval := { lo := 27203646023646201998575487957700, hi := 27203646023646202000575487957701 }
def colGamma_093 : Interval := { lo := 11744138347475961174106793861482, hi := 11744138347475961176106793861483 }
theorem col_ok_093 : checkPairSub (colBeta_093, colGamma_093) (evalCol 93 speedList eList) = true := by decide +kernel

def colBeta_094 : Interval := { lo := 26403139125288829750328657820559, hi := 26403139125288829752328657820560 }
def colGamma_094 : Interval := { lo := 11419622062698154705056015201453, hi := 11419622062698154707056015201454 }
theorem col_ok_094 : checkPairSub (colBeta_094, colGamma_094) (evalCol 94 speedList eList) = true := by decide +kernel

def colBeta_095 : Interval := { lo := 25626899623092136673730420046573, hi := 25626899623092136675730420046574 }
def colGamma_095 : Interval := { lo := 11103638777899671458594637352912, hi := 11103638777899671460594637352913 }
theorem col_ok_095 : checkPairSub (colBeta_095, colGamma_095) (evalCol 95 speedList eList) = true := by decide +kernel

def colBeta_096 : Interval := { lo := 24874192323659781687693235654149, hi := 24874192323659781689693235654150 }
def colGamma_096 : Interval := { lo := 10796015123581869822580609210759, hi := 10796015123581869824580609210760 }
theorem col_ok_096 : checkPairSub (colBeta_096, colGamma_096) (evalCol 96 speedList eList) = true := by decide +kernel

def colBeta_097 : Interval := { lo := 24144298478915997042877272908637, hi := 24144298478915997044877272908638 }
def colGamma_097 : Interval := { lo := 10496574758742106060901882942373, hi := 10496574758742106062901882942374 }
theorem col_ok_097 : checkPairSub (colBeta_097, colGamma_097) (evalCol 97 speedList eList) = true := by decide +kernel

def colBeta_098 : Interval := { lo := 23436517806049525848230737978103, hi := 23436517806049525850230737978104 }
def colGamma_098 : Interval := { lo := 10205140155031779257393878609965, hi := 10205140155031779259393878609966 }
theorem col_ok_098 : checkPairSub (colBeta_098, colGamma_098) (evalCol 98 speedList eList) = true := by decide +kernel

def colBeta_099 : Interval := { lo := 22750165869184724218955171213931, hi := 22750165869184724220955171213932 }
def colGamma_099 : Interval := { lo := 9921531841134111441370854802242, hi := 9921531841134111443370854802243 }
theorem col_ok_099 : checkPairSub (colBeta_099, colGamma_099) (evalCol 99 speedList eList) = true := by decide +kernel

def colBeta_100 : Interval := { lo := 22084577397409041496092861246247, hi := 22084577397409041498092861246248 }
def colGamma_100 : Interval := { lo := 9645570406840393691979566367909, hi := 9645570406840393693979566367910 }
theorem col_ok_100 : checkPairSub (colBeta_100, colGamma_100) (evalCol 100 speedList eList) = true := by decide +kernel

def colBeta_101 : Interval := { lo := 21439104648214512151136587409982, hi := 21439104648214512153136587409983 }
def colGamma_101 : Interval := { lo := 9377076554579115241165932176796, hi := 9377076554579115243165932176797 }
theorem col_ok_101 : checkPairSub (colBeta_101, colGamma_101) (evalCol 101 speedList eList) = true := by decide +kernel

def colBeta_102 : Interval := { lo := 20813117127717296624104199474650, hi := 20813117127717296626104199474651 }
def colGamma_102 : Interval := { lo := 9115871266030053410874431749982, hi := 9115871266030053412874431749983 }
theorem col_ok_102 : checkPairSub (colBeta_102, colGamma_102) (evalCol 102 speedList eList) = true := by decide +kernel

def colBeta_103 : Interval := { lo := 20206002650371175076072283412927, hi := 20206002650371175078072283412928 }
def colGamma_103 : Interval := { lo := 8861776726149899329511506866627, hi := 8861776726149899331511506866628 }
theorem col_ok_103 : checkPairSub (colBeta_103, colGamma_103) (evalCol 103 speedList eList) = true := by decide +kernel

def colBeta_104 : Interval := { lo := 19617166968935488425023769114810, hi := 19617166968935488427023769114811 }
def colGamma_104 : Interval := { lo := 8614616966961441919195193232325, hi := 8614616966961441921195193232326 }
theorem col_ok_104 : checkPairSub (colBeta_104, colGamma_104) (evalCol 104 speedList eList) = true := by decide +kernel

def colBeta_105 : Interval := { lo := 19046031519346383561029064249618, hi := 19046031519346383563029064249619 }
def colGamma_105 : Interval := { lo := 8374216701061260616537369550828, hi := 8374216701061260618537369550829 }
theorem col_ok_105 : checkPairSub (colBeta_105, colGamma_105) (evalCol 105 speedList eList) = true := by decide +kernel

def colBeta_106 : Interval := { lo := 18492037399787235649916758057037, hi := 18492037399787235651916758057038 }
def colGamma_106 : Interval := { lo := 8140404106270349038080809231541, hi := 8140404106270349040080809231542 }
theorem col_ok_106 : checkPairSub (colBeta_106, colGamma_106) (evalCol 106 speedList eList) = true := by decide +kernel

def colBeta_107 : Interval := { lo := 17954641157505325919174958432378, hi := 17954641157505325921174958432379 }
def colGamma_107 : Interval := { lo := 7913008834263998342218356609221, hi := 7913008834263998344218356609222 }
theorem col_ok_107 : checkPairSub (colBeta_107, colGamma_107) (evalCol 107 speedList eList) = true := by decide +kernel

def colBeta_108 : Interval := { lo := 17433315207696046266418502175683, hi := 17433315207696046268418502175684 }
def colGamma_108 : Interval := { lo := 7691862873311178168146461528612, hi := 7691862873311178170146461528613 }
theorem col_ok_108 : checkPairSub (colBeta_108, colGamma_108) (evalCol 108 speedList eList) = true := by decide +kernel

def colBeta_109 : Interval := { lo := 16927550764240672650176854530111, hi := 16927550764240672652176854530112 }
def colGamma_109 : Interval := { lo := 7476801984194369730357975100701, hi := 7476801984194369732357975100702 }
theorem col_ok_109 : checkPairSub (colBeta_109, colGamma_109) (evalCol 109 speedList eList) = true := by decide +kernel

def colBeta_110 : Interval := { lo := 16436853188093544209158130585182, hi := 16436853188093544211158130585183 }
def colGamma_110 : Interval := { lo := 7267664036381219773011587698729, hi := 7267664036381219775011587698730 }
theorem col_ok_110 : checkPairSub (colBeta_110, colGamma_110) (evalCol 110 speedList eList) = true := by decide +kernel

def colBeta_111 : Interval := { lo := 15960744834262010389611541960239, hi := 15960744834262010391611541960240 }
def colGamma_111 : Interval := { lo := 7064290449678329034671515190613, hi := 7064290449678329036671515190614 }
theorem col_ok_111 : checkPairSub (colBeta_111, colGamma_111) (evalCol 111 speedList eList) = true := by decide +kernel

def colBeta_112 : Interval := { lo := 15498761576917280738350722391520, hi := 15498761576917280740350722391521 }
def colGamma_112 : Interval := { lo := 6866525137551360399211431307216, hi := 6866525137551360401211431307217 }
theorem col_ok_112 : checkPairSub (colBeta_112, colGamma_112) (evalCol 112 speedList eList) = true := by decide +kernel

def colBeta_113 : Interval := { lo := 15050456142146661945329718715262, hi := 15050456142146661947329718715263 }
def colGamma_113 : Interval := { lo := 6674215970446668772542746331069, hi := 6674215970446668774542746331070 }
theorem col_ok_113 : checkPairSub (colBeta_113, colGamma_113) (evalCol 113 speedList eList) = true := by decide +kernel

def colBeta_114 : Interval := { lo := 14615394464089652768142018864158, hi := 14615394464089652770142018864159 }
def colGamma_114 : Interval := { lo := 6487213550594911762847735347073, hi := 6487213550594911764847735347074 }
theorem col_ok_114 : checkPairSub (colBeta_114, colGamma_114) (evalCol 114 speedList eList) = true := by decide +kernel

def colBeta_115 : Interval := { lo := 14193157347809746265934502109437, hi := 14193157347809746267934502109438 }
def colGamma_115 : Interval := { lo := 6305372193520251695546832011432, hi := 6305372193520251697546832011433 }
theorem col_ok_115 : checkPairSub (colBeta_115, colGamma_115) (evalCol 115 speedList eList) = true := by decide +kernel

def colBeta_116 : Interval := { lo := 13783338137267717882153555635482, hi := 13783338137267717884153555635483 }
def colGamma_116 : Interval := { lo := 6128548901853592589472805824357, hi := 6128548901853592591472805824358 }
theorem col_ok_116 : checkPairSub (colBeta_116, colGamma_116) (evalCol 116 speedList eList) = true := by decide +kernel

def colBeta_117 : Interval := { lo := 13385546013485356151392694980901, hi := 13385546013485356153392694980902 }
def colGamma_117 : Interval := { lo := 5956605232167963983192626050643, hi := 5956605232167963985192626050644 }
theorem col_ok_117 : checkPairSub (colBeta_117, colGamma_117) (evalCol 117 speedList eList) = true := by decide +kernel

def colBeta_118 : Interval := { lo := 12999400454802332377608357962649, hi := 12999400454802332379608357962650 }
def colGamma_118 : Interval := { lo := 5789404991645637409970110242984, hi := 5789404991645637411970110242985 }
theorem col_ok_118 : checkPairSub (colBeta_118, colGamma_118) (evalCol 118 speedList eList) = true := by decide +kernel

def colBeta_119 : Interval := { lo := 12624534778093138029178807828996, hi := 12624534778093138031178807828997 }
def colGamma_119 : Interval := { lo := 5626815706893837785031057257649, hi := 5626815706893837787031057257650 }
theorem col_ok_119 : checkPairSub (colBeta_119, colGamma_119) (evalCol 119 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_03

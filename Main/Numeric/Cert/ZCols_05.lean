import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_05

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_150 : Interval := { lo := 5068822970465085119450032621920, hi := 5068822970465085121450032621921 }
def colGamma_150 : Interval := { lo := 2293687390598045632405364371949, hi := 2293687390598045634405364371950 }
theorem col_ok_150 : checkPairSub (colBeta_150, colGamma_150) (evalCol 150 speedList eList) = true := by decide +kernel

def colBeta_151 : Interval := { lo := 4918929820086370700477016770889, hi := 4918929820086370702477016770890 }
def colGamma_151 : Interval := { lo := 2226509313250155048756412166837, hi := 2226509313250155050756412166838 }
theorem col_ok_151 : checkPairSub (colBeta_151, colGamma_151) (evalCol 151 speedList eList) = true := by decide +kernel

def colBeta_152 : Interval := { lo := 4773160747219820508202568701851, hi := 4773160747219820510202568701852 }
def colGamma_152 : Interval := { lo := 2161141134662550563245013130847, hi := 2161141134662550565245013130848 }
theorem col_ok_152 : checkPairSub (colBeta_152, colGamma_152) (evalCol 152 speedList eList) = true := by decide +kernel

def colBeta_153 : Interval := { lo := 4631397921365807369493720651245, hi := 4631397921365807371493720651246 }
def colGamma_153 : Interval := { lo := 2097533229052968531217925437376, hi := 2097533229052968533217925437377 }
theorem col_ok_153 : checkPairSub (colBeta_153, colGamma_153) (evalCol 153 speedList eList) = true := by decide +kernel

def colBeta_154 : Interval := { lo := 4493528174836770535859056548847, hi := 4493528174836770537859056548848 }
def colGamma_154 : Interval := { lo := 2035637848991984996519822347795, hi := 2035637848991984998519822347796 }
theorem col_ok_154 : checkPairSub (colBeta_154, colGamma_154) (evalCol 154 speedList eList) = true := by decide +kernel

def colBeta_155 : Interval := { lo := 4359442748283617619241287678835, hi := 4359442748283617621241287678836 }
def colGamma_155 : Interval := { lo := 1975409058489666122831715061820, hi := 1975409058489666124831715061821 }
theorem col_ok_155 : checkPairSub (colBeta_155, colGamma_155) (evalCol 155 speedList eList) = true := by decide +kernel

def colBeta_156 : Interval := { lo := 4229034214971269081697557706652, hi := 4229034214971269083697557706653 }
def colGamma_156 : Interval := { lo := 1916801272251118034081928924357, hi := 1916801272251118036081928924358 }
theorem col_ok_156 : checkPairSub (colBeta_156, colGamma_156) (evalCol 156 speedList eList) = true := by decide +kernel

def colBeta_157 : Interval := { lo := 4102200537905240199347083571187, hi := 4102200537905240201347083571188 }
def colGamma_157 : Interval := { lo := 1859771219050554448859481275523, hi := 1859771219050554450859481275524 }
theorem col_ok_157 : checkPairSub (colBeta_157, colGamma_157) (evalCol 157 speedList eList) = true := by decide +kernel

def colBeta_158 : Interval := { lo := 3978842368914331947650176525664, hi := 3978842368914331949650176525665 }
def colGamma_158 : Interval := { lo := 1804276581657845118115506129370, hi := 1804276581657845120115506129371 }
theorem col_ok_158 : checkPairSub (colBeta_158, colGamma_158) (evalCol 158 speedList eList) = true := by decide +kernel

def colBeta_159 : Interval := { lo := 3858862782891020424869054078834, hi := 3858862782891020426869054078835 }
def colGamma_159 : Interval := { lo := 1750276069915995948382182048011, hi := 1750276069915995950382182048012 }
theorem col_ok_159 : checkPairSub (colBeta_159, colGamma_159) (evalCol 159 speedList eList) = true := by decide +kernel

def colBeta_160 : Interval := { lo := 3742168054567576737735964890564, hi := 3742168054567576739735964890565 }
def colGamma_160 : Interval := { lo := 1697729633088918351568662803095, hi := 1697729633088918353568662803096 }
theorem col_ok_160 : checkPairSub (colBeta_160, colGamma_160) (evalCol 160 speedList eList) = true := by decide +kernel

def colBeta_161 : Interval := { lo := 3628667976399321809498258698559, hi := 3628667976399321811498258698560 }
def colGamma_161 : Interval := { lo := 1646598684275292168637016005648, hi := 1646598684275292170637016005649 }
theorem col_ok_161 : checkPairSub (colBeta_161, colGamma_161) (evalCol 161 speedList eList) = true := by decide +kernel

def colBeta_162 : Interval := { lo := 3518274747002608734351236995749, hi := 3518274747002608736351236995750 }
def colGamma_162 : Interval := { lo := 1596845625570993727472986446292, hi := 1596845625570993729472986446293 }
theorem col_ok_162 : checkPairSub (colBeta_162, colGamma_162) (evalCol 162 speedList eList) = true := by decide +kernel

def colBeta_163 : Interval := { lo := 3410903504363885194573700341478, hi := 3410903504363885196573700341479 }
def colGamma_163 : Interval := { lo := 1548433949924544708064117013358, hi := 1548433949924544710064117013359 }
theorem col_ok_163 : checkPairSub (colBeta_163, colGamma_163) (evalCol 163 speedList eList) = true := by decide +kernel

def colBeta_164 : Interval := { lo := 3306470763444930550143561370487, hi := 3306470763444930552143561370488 }
def colGamma_164 : Interval := { lo := 1501327752898607361110120989368, hi := 1501327752898607363110120989369 }
theorem col_ok_164 : checkPairSub (colBeta_164, colGamma_164) (evalCol 164 speedList eList) = true := by decide +kernel

def colBeta_165 : Interval := { lo := 3204897792738510653901273398337, hi := 3204897792738510655901273398338 }
def colGamma_165 : Interval := { lo := 1455493128067735470917273255738, hi := 1455493128067735472917273255739 }
theorem col_ok_165 : checkPairSub (colBeta_165, colGamma_165) (evalCol 165 speedList eList) = true := by decide +kernel

def colBeta_166 : Interval := { lo := 3106106992314706203439739862860, hi := 3106106992314706205439739862861 }
def colGamma_166 : Interval := { lo := 1410896628992527869007056973635, hi := 1410896628992527871007056973636 }
theorem col_ok_166 : checkPairSub (colBeta_166, colGamma_166) (evalCol 166 speedList eList) = true := by decide +kernel

def colBeta_167 : Interval := { lo := 3010022219979492397140720611354, hi := 3010022219979492399140720611355 }
def colGamma_167 : Interval := { lo := 1367505266839173865054819640999, hi := 1367505266839173867054819641000 }
theorem col_ok_167 : checkPairSub (colBeta_167, colGamma_167) (evalCol 167 speedList eList) = true := by decide +kernel

def colBeta_168 : Interval := { lo := 2916571585969384012041088367215, hi := 2916571585969384014041088367216 }
def colGamma_168 : Interval := { lo := 1325287981263753074422467521411, hi := 1325287981263753076422467521412 }
theorem col_ok_168 : checkPairSub (colBeta_168, colGamma_168) (evalCol 168 speedList eList) = true := by decide +kernel

def colBeta_169 : Interval := { lo := 2825684529377740260253086680250, hi := 2825684529377740262253086680251 }
def colGamma_169 : Interval := { lo := 1284214136539953494590300844599, hi := 1284214136539953496590300844600 }
theorem col_ok_169 : checkPairSub (colBeta_169, colGamma_169) (evalCol 169 speedList eList) = true := by decide +kernel

def colBeta_170 : Interval := { lo := 2737290867780395173058774019602, hi := 2737290867780395175058774019603 }
def colGamma_170 : Interval := { lo := 1244253307411932018224177381139, hi := 1244253307411932020224177381140 }
theorem col_ok_170 : checkPairSub (colBeta_170, colGamma_170) (evalCol 170 speedList eList) = true := by decide +kernel

def colBeta_171 : Interval := { lo := 2651326583392655050580121762380, hi := 2651326583392655052580121762381 }
def colGamma_171 : Interval := { lo := 1205377627871424267356721374541, hi := 1205377627871424269356721374542 }
theorem col_ok_171 : checkPairSub (colBeta_171, colGamma_171) (evalCol 171 speedList eList) = true := by decide +kernel

def colBeta_172 : Interval := { lo := 2567725258623646103846759545043, hi := 2567725258623646105846759545044 }
def colGamma_172 : Interval := { lo := 1167558184074564640218102920861, hi := 1167558184074564642218102920862 }
theorem col_ok_172 : checkPairSub (colBeta_172, colGamma_172) (evalCol 172 speedList eList) = true := by decide +kernel

def colBeta_173 : Interval := { lo := 2486425385817218056985551296144, hi := 2486425385817218058985551296145 }
def colGamma_173 : Interval := { lo := 1130768185545361987296122113956, hi := 1130768185545361989296122113957 }
theorem col_ok_173 : checkPairSub (colBeta_173, colGamma_173) (evalCol 173 speedList eList) = true := by decide +kernel

def colBeta_174 : Interval := { lo := 2407365422157024567658218059542, hi := 2407365422157024569658218059543 }
def colGamma_174 : Interval := { lo := 1094980768892420889673022795317, hi := 1094980768892420891673022795318 }
theorem col_ok_174 : checkPairSub (colBeta_174, colGamma_174) (evalCol 174 speedList eList) = true := by decide +kernel

def colBeta_175 : Interval := { lo := 2330487226817850249793383620811, hi := 2330487226817850251793383620812 }
def colGamma_175 : Interval := { lo := 1060170532526151426112596052813, hi := 1060170532526151428112596052814 }
theorem col_ok_175 : checkPairSub (colBeta_175, colGamma_175) (evalCol 175 speedList eList) = true := by decide +kernel

def colBeta_176 : Interval := { lo := 2255732825613583744554205866865, hi := 2255732825613583746554205866866 }
def colGamma_176 : Interval := { lo := 1026312061846689354873254669020, hi := 1026312061846689356873254669021 }
theorem col_ok_176 : checkPairSub (colBeta_176, colGamma_176) (evalCol 176 speedList eList) = true := by decide +kernel

def colBeta_177 : Interval := { lo := 2183047225415280056594558524015, hi := 2183047225415280058594558524016 }
def colGamma_177 : Interval := { lo := 993381315034855423911251851902, hi := 993381315034855425911251851903 }
theorem col_ok_177 : checkPairSub (colBeta_177, colGamma_177) (evalCol 177 speedList eList) = true := by decide +kernel

def colBeta_178 : Interval := { lo := 2112376923289499379703411470831, hi := 2112376923289499381703411470832 }
def colGamma_178 : Interval := { lo := 961354789312854841472376763403, hi := 961354789312854843472376763404 }
theorem col_ok_178 : checkPairSub (colBeta_178, colGamma_178) (evalCol 178 speedList eList) = true := by decide +kernel

def colBeta_179 : Interval := { lo := 2043668670500036817576847582340, hi := 2043668670500036819576847582341 }
def colGamma_179 : Interval := { lo := 930209138170724520353746183452, hi := 930209138170724522353746183453 }
theorem col_ok_179 : checkPairSub (colBeta_179, colGamma_179) (evalCol 179 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_05

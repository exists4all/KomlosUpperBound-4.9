import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.Cert.PsiIntervals
import Main.Numeric.Cert.ZColTheory

namespace KomlosConjecture.Numeric.Cert.PsiCache_01

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.PsiIntervals
open KomlosConjecture.Numeric.Cert.ZColTheory

def p1C_060 : Interval := { lo := 417810892649042026146086474257, hi := 417810892649042026146286474258 }
def d1C_060 : Interval := { lo := 1534673623181567965295728259787, hi := 1534673623181567965295928259788 }
def d50C_060 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_060 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_060 : Interval := { lo := 17981881111690192133746237184234, hi := 17981881111690192133746437184235 }
theorem p1C_ok_060 : checkIntervalSub p1C_060 (psiAtOneInt ⟨60, by decide⟩) = true := by decide +kernel
theorem d1C_ok_060 : checkIntervalSub d1C_060 (psiDerivAtOneInt ⟨60, by decide⟩) = true := by decide +kernel
theorem d50C_ok_060 : checkIntervalSub d50C_060 (psiDerivAt1_50Int ⟨60, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_060 : checkIntervalSub gm3C_060 (gMin3Int ⟨60, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_060 : checkIntervalSub xinvC_060 (xInvSqrtTwoPiList.getD 60 (ofInt 0)) = true := by decide +kernel

def p1C_061 : Interval := { lo := 487085926510453184307993252556, hi := 487085926510453184308193252557 }
def d1C_061 : Interval := { lo := 1736163906999671292783956323170, hi := 1736163906999671292784156323171 }
def d50C_061 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_061 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_061 : Interval := { lo := 18367144592739227251690485927672, hi := 18367144592739227251690685927673 }
theorem p1C_ok_061 : checkIntervalSub p1C_061 (psiAtOneInt ⟨61, by decide⟩) = true := by decide +kernel
theorem d1C_ok_061 : checkIntervalSub d1C_061 (psiDerivAtOneInt ⟨61, by decide⟩) = true := by decide +kernel
theorem d50C_ok_061 : checkIntervalSub d50C_061 (psiDerivAt1_50Int ⟨61, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_061 : checkIntervalSub gm3C_061 (gMin3Int ⟨61, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_061 : checkIntervalSub xinvC_061 (xInvSqrtTwoPiList.getD 61 (ofInt 0)) = true := by decide +kernel

def p1C_062 : Interval := { lo := 564364438097256319224697135797, hi := 564364438097256319224897135798 }
def d1C_062 : Interval := { lo := 1953252322626794614217109361588, hi := 1953252322626794614217309361589 }
def d50C_062 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_062 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_062 : Interval := { lo := 18756241541261387097176468489452, hi := 18756241541261387097176668489453 }
theorem p1C_ok_062 : checkIntervalSub p1C_062 (psiAtOneInt ⟨62, by decide⟩) = true := by decide +kernel
theorem d1C_ok_062 : checkIntervalSub d1C_062 (psiDerivAtOneInt ⟨62, by decide⟩) = true := by decide +kernel
theorem d50C_ok_062 : checkIntervalSub d50C_062 (psiDerivAt1_50Int ⟨62, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_062 : checkIntervalSub gm3C_062 (gMin3Int ⟨62, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_062 : checkIntervalSub xinvC_062 (xInvSqrtTwoPiList.getD 62 (ofInt 0)) = true := by decide +kernel

def p1C_063 : Interval := { lo := 650134437821666990423936789065, hi := 650134437821666990424136789066 }
def d1C_063 : Interval := { lo := 2186109737899468356499161246241, hi := 2186109737899468356499361246242 }
def d50C_063 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_063 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_063 : Interval := { lo := 19149229459268768541117310876850, hi := 19149229459268768541117510876851 }
theorem p1C_ok_063 : checkIntervalSub p1C_063 (psiAtOneInt ⟨63, by decide⟩) = true := by decide +kernel
theorem d1C_ok_063 : checkIntervalSub d1C_063 (psiDerivAtOneInt ⟨63, by decide⟩) = true := by decide +kernel
theorem d50C_ok_063 : checkIntervalSub d50C_063 (psiDerivAt1_50Int ⟨63, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_063 : checkIntervalSub gm3C_063 (gMin3Int ⟨63, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_063 : checkIntervalSub xinvC_063 (xInvSqrtTwoPiList.getD 63 (ofInt 0)) = true := by decide +kernel

def p1C_064 : Interval := { lo := 744878086323289044756625337120, hi := 744878086323289044756825337121 }
def d1C_064 : Interval := { lo := 2434852969073190546720646387619, hi := 2434852969073190546720846387620 }
def d50C_064 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_064 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_064 : Interval := { lo := 19546167004592807084997257207840, hi := 19546167004592807084997457207841 }
theorem p1C_ok_064 : checkIntervalSub p1C_064 (psiAtOneInt ⟨64, by decide⟩) = true := by decide +kernel
theorem d1C_ok_064 : checkIntervalSub d1C_064 (psiDerivAtOneInt ⟨64, by decide⟩) = true := by decide +kernel
theorem d50C_ok_064 : checkIntervalSub d50C_064 (psiDerivAt1_50Int ⟨64, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_064 : checkIntervalSub gm3C_064 (gMin3Int ⟨64, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_064 : checkIntervalSub xinvC_064 (xInvSqrtTwoPiList.getD 64 (ofInt 0)) = true := by decide +kernel

def p1C_065 : Interval := { lo := 849070261682963754999792607764, hi := 849070261682963754999992607765 }
def d1C_065 : Interval := { lo := 2699548325659402597528110020535, hi := 2699548325659402597528310020536 }
def d50C_065 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_065 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_065 : Interval := { lo := 19947114020071633896997202996719, hi := 19947114020071633896997402996720 }
theorem p1C_ok_065 : checkIntervalSub p1C_065 (psiAtOneInt ⟨65, by decide⟩) = true := by decide +kernel
theorem d1C_ok_065 : checkIntervalSub d1C_065 (psiDerivAtOneInt ⟨65, by decide⟩) = true := by decide +kernel
theorem d50C_ok_065 : checkIntervalSub d50C_065 (psiDerivAt1_50Int ⟨65, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_065 : checkIntervalSub gm3C_065 (gMin3Int ⟨65, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_065 : checkIntervalSub xinvC_065 (xInvSqrtTwoPiList.getD 65 (ofInt 0)) = true := by decide +kernel

def p1C_066 : Interval := { lo := 963177337662652875259712107472, hi := 963177337662652875259912107473 }
def d1C_066 : Interval := { lo := 2980215406578909420988569299537, hi := 2980215406578909420988769299538 }
def d50C_066 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_066 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_066 : Interval := { lo := 20352131563626387884753493412896, hi := 20352131563626387884753693412897 }
theorem p1C_ok_066 : checkIntervalSub p1C_066 (psiAtOneInt ⟨66, by decide⟩) = true := by decide +kernel
theorem d1C_ok_066 : checkIntervalSub d1C_066 (psiDerivAtOneInt ⟨66, by decide⟩) = true := by decide +kernel
theorem d50C_ok_066 : checkIntervalSub d50C_066 (psiDerivAt1_50Int ⟨66, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_066 : checkIntervalSub gm3C_066 (gMin3Int ⟨66, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_066 : checkIntervalSub xinvC_066 (xInvSqrtTwoPiList.getD 66 (ofInt 0)) = true := by decide +kernel

def p1C_067 : Interval := { lo := 1087656165321712761296587401303, hi := 1087656165321712761296787401304 }
def d1C_067 : Interval := { lo := 3276831049177973050564189181884, hi := 3276831049177973050564389181885 }
def d50C_067 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_067 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_067 : Interval := { lo := 20761281939258231198915460261891, hi := 20761281939258231198915660261892 }
theorem p1C_ok_067 : checkIntervalSub p1C_067 (psiAtOneInt ⟨67, by decide⟩) = true := by decide +kernel
theorem d1C_ok_067 : checkIntervalSub d1C_067 (psiDerivAtOneInt ⟨67, by decide⟩) = true := by decide +kernel
theorem d50C_ok_067 : checkIntervalSub d50C_067 (psiDerivAt1_50Int ⟨67, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_067 : checkIntervalSub gm3C_067 (gMin3Int ⟨67, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_067 : checkIntervalSub xinvC_067 (xInvSqrtTwoPiList.getD 67 (ofInt 0)) = true := by decide +kernel

def p1C_068 : Interval := { lo := 1222953247921294181896105734411, hi := 1222953247921294181896305734412 }
def d1C_068 : Interval := { lo := 3589333346323883305542892177611, hi := 3589333346323883305543092177612 }
def d50C_068 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_068 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_068 : Interval := { lo := 21174628728999119059889344719594, hi := 21174628728999119059889544719595 }
theorem p1C_ok_068 : checkIntervalSub p1C_068 (psiAtOneInt ⟨68, by decide⟩) = true := by decide +kernel
theorem d1C_ok_068 : checkIntervalSub d1C_068 (psiDerivAtOneInt ⟨68, by decide⟩) = true := by decide +kernel
theorem d50C_ok_068 : checkIntervalSub d50C_068 (psiDerivAt1_50Int ⟨68, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_068 : checkIntervalSub gm3C_068 (gMin3Int ⟨68, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_068 : checkIntervalSub xinvC_068 (xInvSqrtTwoPiList.getD 68 (ofInt 0)) = true := by decide +kernel

def p1C_069 : Interval := { lo := 1369504097266576189855491508944, hi := 1369504097266576189855691508945 }
def d1C_069 : Interval := { lo := 3917625660008650278462324783337, hi := 3917625660008650278462524783338 }
def d50C_069 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_069 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_069 : Interval := { lo := 21592236825850737723553681594386, hi := 21592236825850737723553881594387 }
theorem p1C_ok_069 : checkIntervalSub p1C_069 (psiAtOneInt ⟨69, by decide⟩) = true := by decide +kernel
theorem d1C_ok_069 : checkIntervalSub d1C_069 (psiDerivAtOneInt ⟨69, by decide⟩) = true := by decide +kernel
theorem d50C_ok_069 : checkIntervalSub d50C_069 (psiDerivAt1_50Int ⟨69, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_069 : checkIntervalSub gm3C_069 (gMin3Int ⟨69, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_069 : checkIntervalSub xinvC_069 (xInvSqrtTwoPiList.getD 69 (ofInt 0)) = true := by decide +kernel

def p1C_070 : Interval := { lo := 1527732758458344864759042784970, hi := 1527732758458344864759242784971 }
def d1C_070 : Interval := { lo := 4261580572313559804996955045126, hi := 4261580572313559804997155045127 }
def d50C_070 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_070 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_070 : Interval := { lo := 22014172467747450881142001234721, hi := 22014172467747450881142201234722 }
theorem p1C_ok_070 : checkIntervalSub p1C_070 (psiAtOneInt ⟨70, by decide⟩) = true := by decide +kernel
theorem d1C_ok_070 : checkIntervalSub d1C_070 (psiDerivAtOneInt ⟨70, by decide⟩) = true := by decide +kernel
theorem d50C_ok_070 : checkIntervalSub d50C_070 (psiDerivAt1_50Int ⟨70, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_070 : checkIntervalSub gm3C_070 (gMin3Int ⟨70, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_070 : checkIntervalSub xinvC_070 (xInvSqrtTwoPiList.getD 70 (ofInt 0)) = true := by decide +kernel

def p1C_071 : Interval := { lo := 1698051489340610348071629080220, hi := 1698051489340610348071829080221 }
def d1C_071 : Interval := { lo := 4621043726010327942919128740992, hi := 4621043726010327942919328740993 }
def d50C_071 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_071 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_071 : Interval := { lo := 22440503272580588134121865871308, hi := 22440503272580588134122065871309 }
theorem p1C_ok_071 : checkIntervalSub p1C_071 (psiAtOneInt ⟨71, by decide⟩) = true := by decide +kernel
theorem d1C_ok_071 : checkIntervalSub d1C_071 (psiDerivAtOneInt ⟨71, by decide⟩) = true := by decide +kernel
theorem d50C_ok_071 : checkIntervalSub d50C_071 (psiDerivAt1_50Int ⟨71, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_071 : checkIntervalSub gm3C_071 (gMin3Int ⟨71, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_071 : checkIntervalSub xinvC_071 (xInvSqrtTwoPiList.getD 71 (ofInt 0)) = true := by decide +kernel

def p1C_072 : Interval := { lo := 1880860580654383503217573963527, hi := 1880860580654383503217773963528 }
def d1C_072 : Interval := { lo := 4995837517375492965683853769897, hi := 4995837517375492965684053769898 }
def d50C_072 : Interval := { lo := -100000000, hi := 100000001 }
def gm3C_072 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_072 : Interval := { lo := 22871298274322972897604137467442, hi := 22871298274322972897604337467443 }
theorem p1C_ok_072 : checkIntervalSub p1C_072 (psiAtOneInt ⟨72, by decide⟩) = true := by decide +kernel
theorem d1C_ok_072 : checkIntervalSub d1C_072 (psiDerivAtOneInt ⟨72, by decide⟩) = true := by decide +kernel
theorem d50C_ok_072 : checkIntervalSub d50C_072 (psiDerivAt1_50Int ⟨72, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_072 : checkIntervalSub gm3C_072 (gMin3Int ⟨72, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_072 : checkIntervalSub xinvC_072 (xInvSqrtTwoPiList.getD 72 (ofInt 0)) = true := by decide +kernel

def p1C_073 : Interval := { lo := 2076548302961465266747671914655, hi := 2076548302961465266747871914656 }
def d1C_073 : Interval := { lo := 5385764612924043448805653621025, hi := 5385764612924043448805853621026 }
def d50C_073 : Interval := { lo := -99999998, hi := 100000003 }
def gm3C_073 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_073 : Interval := { lo := 23306627960294224869123064554061, hi := 23306627960294224869123264554062 }
theorem p1C_ok_073 : checkIntervalSub p1C_073 (psiAtOneInt ⟨73, by decide⟩) = true := by decide +kernel
theorem d1C_ok_073 : checkIntervalSub d1C_073 (psiDerivAtOneInt ⟨73, by decide⟩) = true := by decide +kernel
theorem d50C_ok_073 : checkIntervalSub d50C_073 (psiDerivAt1_50Int ⟨73, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_073 : checkIntervalSub gm3C_073 (gMin3Int ⟨73, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_073 : checkIntervalSub xinvC_073 (xInvSqrtTwoPiList.getD 73 (ofInt 0)) = true := by decide +kernel

def p1C_074 : Interval := { lo := 2285490966716406656639565088284, hi := 2285490966716406656639765088285 }
def d1C_074 : Interval := { lo := 5790611269730207783589406900394, hi := 5790611269730207783589606900395 }
def d50C_074 : Interval := { lo := -99999962, hi := 100000039 }
def gm3C_074 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_074 : Interval := { lo := 23746564309609087972615736900856, hi := 23746564309609087972615936900857 }
theorem p1C_ok_074 : checkIntervalSub p1C_074 (psiAtOneInt ⟨74, by decide⟩) = true := by decide +kernel
theorem d1C_ok_074 : checkIntervalSub d1C_074 (psiDerivAtOneInt ⟨74, by decide⟩) = true := by decide +kernel
theorem d50C_ok_074 : checkIntervalSub d50C_074 (psiDerivAt1_50Int ⟨74, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_074 : checkIntervalSub gm3C_074 (gMin3Int ⟨74, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_074 : checkIntervalSub xinvC_074 (xInvSqrtTwoPiList.getD 74 (ofInt 0)) = true := by decide +kernel

def p1C_075 : Interval := { lo := 2508053082378528734146053255639, hi := 2508053082378528734146253255640 }
def d1C_075 : Interval := { lo := 6210150445840416987203916764883, hi := 6210150445840416987204116764884 }
def d50C_075 : Interval := { lo := -99999493, hi := 100000508 }
def gm3C_075 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_075 : Interval := { lo := 24191180832852832598485990868361, hi := 24191180832852832598486190868362 }
theorem p1C_ok_075 : checkIntervalSub p1C_075 (psiAtOneInt ⟨75, by decide⟩) = true := by decide +kernel
theorem d1C_ok_075 : checkIntervalSub d1C_075 (psiDerivAtOneInt ⟨75, by decide⟩) = true := by decide +kernel
theorem d50C_ok_075 : checkIntervalSub d50C_075 (psiDerivAt1_50Int ⟨75, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_075 : checkIntervalSub gm3C_075 (gMin3Int ⟨75, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_075 : checkIntervalSub xinvC_075 (xInvSqrtTwoPiList.getD 75 (ofInt 0)) = true := by decide +kernel

def p1C_076 : Interval := { lo := 2744587608116396943113171513952, hi := 2744587608116396943113371513953 }
def d1C_076 : Interval := { lo := 6644144693064469313045581736071, hi := 6644144693064469313045781736072 }
def d50C_076 : Interval := { lo := -99993967, hi := 100006034 }
def gm3C_076 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_076 : Interval := { lo := 24640552613029665402173038995947, hi := 24640552613029665402173238995948 }
theorem p1C_ok_076 : checkIntervalSub p1C_076 (psiAtOneInt ⟨76, by decide⟩) = true := by decide +kernel
theorem d1C_ok_076 : checkIntervalSub d1C_076 (psiDerivAtOneInt ⟨76, by decide⟩) = true := by decide +kernel
theorem d50C_ok_076 : checkIntervalSub d50C_076 (psiDerivAt1_50Int ⟨76, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_076 : checkIntervalSub gm3C_076 (gMin3Int ⟨76, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_076 : checkIntervalSub xinvC_076 (xInvSqrtTwoPiList.getD 76 (ofInt 0)) = true := by decide +kernel

def p1C_077 : Interval := { lo := 2995436273419858502510112202073, hi := 2995436273419858502510312202074 }
def d1C_077 : Interval := { lo := 7092348829241025161244529493565, hi := 7092348829241025161244729493566 }
def d50C_077 : Interval := { lo := -99935521, hi := 100064480 }
def gm3C_077 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_077 : Interval := { lo := 25094756347832055547835216673291, hi := 25094756347832055547835416673292 }
theorem p1C_ok_077 : checkIntervalSub p1C_077 (psiAtOneInt ⟨77, by decide⟩) = true := by decide +kernel
theorem d1C_ok_077 : checkIntervalSub d1C_077 (psiDerivAtOneInt ⟨77, by decide⟩) = true := by decide +kernel
theorem d50C_ok_077 : checkIntervalSub d50C_077 (psiDerivAt1_50Int ⟨77, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_077 : checkIntervalSub gm3C_077 (gMin3Int ⟨77, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_077 : checkIntervalSub xinvC_077 (xInvSqrtTwoPiList.getD 77 (ofInt 0)) = true := by decide +kernel

def p1C_078 : Interval := { lo := 3260929967762590822422302716986, hi := 3260929967762590822422502716987 }
def d1C_078 : Interval := { lo := 7554512391006685294007782734931, hi := 7554512391006685294007982734932 }
def d50C_078 : Interval := { lo := -99377085, hi := 100622916 }
def gm3C_078 : Interval := { lo := 44626032029685965786655994152802, hi := 44626032029685965786656194152803 }
def xinvC_078 : Interval := { lo := 25553870393280958019396444920121, hi := 25553870393280958019396644920122 }
theorem p1C_ok_078 : checkIntervalSub p1C_078 (psiAtOneInt ⟨78, by decide⟩) = true := by decide +kernel
theorem d1C_ok_078 : checkIntervalSub d1C_078 (psiDerivAtOneInt ⟨78, by decide⟩) = true := by decide +kernel
theorem d50C_ok_078 : checkIntervalSub d50C_078 (psiDerivAt1_50Int ⟨78, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_078 : checkIntervalSub gm3C_078 (gMin3Int ⟨78, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_078 : checkIntervalSub xinvC_078 (xInvSqrtTwoPiList.getD 78 (ofInt 0)) = true := by decide +kernel

def p1C_079 : Interval := { lo := 3541389184320749015907523234249, hi := 3541389184320749015907723234250 }
def d1C_079 : Interval := { lo := 8030381871251057934245730513628, hi := 8030381871251057934245930513629 }
def d50C_079 : Interval := { lo := -94531177, hi := 105468824 }
def gm3C_079 : Interval := { lo := 44604770395912610501038484654890, hi := 44604770395912610501038684654891 }
def xinvC_079 : Interval := { lo := 26017974808789087691735512604416, hi := 26017974808789087691735712604417 }
theorem p1C_ok_079 : checkIntervalSub p1C_079 (psiAtOneInt ⟨79, by decide⟩) = true := by decide +kernel
theorem d1C_ok_079 : checkIntervalSub d1C_079 (psiDerivAtOneInt ⟨79, by decide⟩) = true := by decide +kernel
theorem d50C_ok_079 : checkIntervalSub d50C_079 (psiDerivAt1_50Int ⟨79, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_079 : checkIntervalSub gm3C_079 (gMin3Int ⟨79, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_079 : checkIntervalSub xinvC_079 (xInvSqrtTwoPiList.getD 79 (ofInt 0)) = true := by decide +kernel

def p1C_080 : Interval := { lo := 3837124509626408020874021888340, hi := 3837124509626408020874221888341 }
def d1C_080 : Interval := { lo := 8519702747909291348656599333152, hi := 8519702747909291348656799333153 }
def d50C_080 : Interval := { lo := -56148982, hi := 143851019 }
def gm3C_080 : Interval := { lo := 44466934907756400625607362826622, hi := 44466934907756400625607562826623 }
def xinvC_080 : Interval := { lo := 26487151403701677797652056438266, hi := 26487151403701677797652256438267 }
theorem p1C_ok_080 : checkIntervalSub p1C_080 (psiAtOneInt ⟨80, by decide⟩) = true := by decide +kernel
theorem d1C_ok_080 : checkIntervalSub d1C_080 (psiDerivAtOneInt ⟨80, by decide⟩) = true := by decide +kernel
theorem d50C_ok_080 : checkIntervalSub d50C_080 (psiDerivAt1_50Int ⟨80, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_080 : checkIntervalSub gm3C_080 (gMin3Int ⟨80, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_080 : checkIntervalSub xinvC_080 (xInvSqrtTwoPiList.getD 80 (ofInt 0)) = true := by decide +kernel

def p1C_081 : Interval := { lo := 4148437150898955987941203836583, hi := 4148437150898955987941403836584 }
def d1C_081 : Interval := { lo := 9022221312620395427216911129063, hi := 9022221312620395427217111129064 }
def d50C_081 : Interval := { lo := 222636225, hi := 422636226 }
def gm3C_081 : Interval := { lo := 44203956081010414560291763139010, hi := 44203956081010414560291963139011 }
def xinvC_081 : Interval := { lo := 26961483785371549113523727127433, hi := 26961483785371549113523927127434 }
theorem p1C_ok_081 : checkIntervalSub p1C_081 (psiAtOneInt ⟨81, by decide⟩) = true := by decide +kernel
theorem d1C_ok_081 : checkIntervalSub d1C_081 (psiDerivAtOneInt ⟨81, by decide⟩) = true := by decide +kernel
theorem d50C_ok_081 : checkIntervalSub d50C_081 (psiDerivAt1_50Int ⟨81, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_081 : checkIntervalSub gm3C_081 (gMin3Int ⟨81, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_081 : checkIntervalSub xinvC_081 (xInvSqrtTwoPiList.getD 81 (ofInt 0)) = true := by decide +kernel

def p1C_082 : Interval := { lo := 4475619493638775572170524568235, hi := 4475619493638775572170724568236 }
def d1C_082 : Interval := { lo := 9537686309150198779442065931127, hi := 9537686309150198779442265931128 }
def d50C_082 : Interval := { lo := 2087738718, hi := 2287738719 }
def gm3C_082 : Interval := { lo := 43819648375302099737293662672498, hi := 43819648375302099737293862672499 }
def xinvC_082 : Interval := { lo := 27441057408827827847250333404326, hi := 27441057408827827847250533404327 }
theorem p1C_ok_082 : checkIntervalSub p1C_082 (psiAtOneInt ⟨82, by decide⟩) = true := by decide +kernel
theorem d1C_ok_082 : checkIntervalSub d1C_082 (psiDerivAtOneInt ⟨82, by decide⟩) = true := by decide +kernel
theorem d50C_ok_082 : checkIntervalSub d50C_082 (psiDerivAt1_50Int ⟨82, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_082 : checkIntervalSub gm3C_082 (gMin3Int ⟨82, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_082 : checkIntervalSub xinvC_082 (xInvSqrtTwoPiList.getD 82 (ofInt 0)) = true := by decide +kernel

def p1C_083 : Interval := { lo := 4818955682874601698736539798475, hi := 4818955682874601698736739798476 }
def d1C_083 : Interval := { lo := 10065850392420777355010115842271, hi := 10065850392420777355010315842272 }
def d50C_083 : Interval := { lo := 13628129845, hi := 13828129846 }
def gm3C_083 : Interval := { lo := 43318206673567217626800678217590, hi := 43318206673567217626800878217591 }
def xinvC_083 : Interval := { lo := 27925959628100287455796124195406, hi := 27925959628100287455796324195407 }
theorem p1C_ok_083 : checkIntervalSub p1C_083 (psiAtOneInt ⟨83, by decide⟩) = true := by decide +kernel
theorem d1C_ok_083 : checkIntervalSub d1C_083 (psiDerivAtOneInt ⟨83, by decide⟩) = true := by decide +kernel
theorem d50C_ok_083 : checkIntervalSub d50C_083 (psiDerivAt1_50Int ⟨83, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_083 : checkIntervalSub gm3C_083 (gMin3Int ⟨83, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_083 : checkIntervalSub xinvC_083 (xInvSqrtTwoPiList.getD 83 (ofInt 0)) = true := by decide +kernel

def p1C_084 : Interval := { lo := 5178722222221180510197703927583, hi := 5178722222221180510197903927584 }
def d1C_084 : Interval := { lo := 10606471419574758531307431022631, hi := 10606471419574758531307631022632 }
def d50C_084 : Interval := { lo := 79927185499, hi := 80127185500 }
def gm3C_084 : Interval := { lo := 42704139253628929121598627341485, hi := 42704139253628929121598827341486 }
def xinvC_084 : Interval := { lo := 28416279749264059462202761810968, hi := 28416279749264059462202961810969 }
theorem p1C_ok_084 : checkIntervalSub p1C_084 (psiAtOneInt ⟨84, by decide⟩) = true := by decide +kernel
theorem d1C_ok_084 : checkIntervalSub d1C_084 (psiDerivAtOneInt ⟨84, by decide⟩) = true := by decide +kernel
theorem d50C_ok_084 : checkIntervalSub d50C_084 (psiDerivAt1_50Int ⟨84, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_084 : checkIntervalSub gm3C_084 (gMin3Int ⟨84, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_084 : checkIntervalSub xinvC_084 (xInvSqrtTwoPiList.getD 84 (ofInt 0)) = true := by decide +kernel

def p1C_085 : Interval := { lo := 5555188585622184533241016037816, hi := 5555188585622184533241216037817 }
def d1C_085 : Interval := { lo := 11159313584796345936065583682416, hi := 11159313584796345936065783682417 }
def d50C_085 : Interval := { lo := 434860853869, hi := 435060853870 }
def gm3C_085 : Interval := { lo := 41982205729004070065870605273820, hi := 41982205729004070065870805273821 }
def xinvC_085 : Interval := { lo := 28912109085272368232726327939064, hi := 28912109085272368232726527939065 }
theorem p1C_ok_085 : checkIntervalSub p1C_085 (psiAtOneInt ⟨85, by decide⟩) = true := by decide +kernel
theorem d1C_ok_085 : checkIntervalSub d1C_085 (psiDerivAtOneInt ⟨85, by decide⟩) = true := by decide +kernel
theorem d50C_ok_085 : checkIntervalSub d50C_085 (psiDerivAt1_50Int ⟨85, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_085 : checkIntervalSub gm3C_085 (gMin3Int ⟨85, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_085 : checkIntervalSub xinvC_085 (xInvSqrtTwoPiList.getD 85 (ofInt 0)) = true := by decide +kernel

def p1C_086 : Interval := { lo := 5948617837321778280086352556278, hi := 5948617837321778280086552556279 }
def d1C_086 : Interval := { lo := 11724148409666870294390764598881, hi := 11724148409666870294390964598882 }
def d50C_086 : Interval := { lo := 2211630065659, hi := 2211830065660 }
def gm3C_086 : Interval := { lo := 41157360043988075176026724718758, hi := 41157360043988075176026924718759 }
def xinvC_086 : Interval := { lo := 29413541012648002526080668825670, hi := 29413541012648002526080868825671 }
theorem p1C_ok_086 : checkIntervalSub p1C_086 (psiAtOneInt ⟨86, by decide⟩) = true := by decide +kernel
theorem d1C_ok_086 : checkIntervalSub d1C_086 (psiDerivAtOneInt ⟨86, by decide⟩) = true := by decide +kernel
theorem d50C_ok_086 : checkIntervalSub d50C_086 (psiDerivAt1_50Int ⟨86, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_086 : checkIntervalSub gm3C_086 (gMin3Int ⟨86, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_086 : checkIntervalSub xinvC_086 (xInvSqrtTwoPiList.getD 86 (ofInt 0)) = true := by decide +kernel

def p1C_087 : Interval := { lo := 6359267256225469001409661969184, hi := 6359267256225469001409861969185 }
def d1C_087 : Interval := { lo := 12300755600699521484090047985974, hi := 12300755600699521484090247985975 }
def d50C_087 : Interval := { lo := 10555413314732, hi := 10555613314733 }
def gm3C_087 : Interval := { lo := 40234698509855126856323938589767, hi := 40234698509855126856324138589768 }
def xinvC_087 : Interval := { lo := 29920671030107450845495854495078, hi := 29920671030107450845496054495079 }
theorem p1C_ok_087 : checkIntervalSub p1C_087 (psiAtOneInt ⟨87, by decide⟩) = true := by decide +kernel
theorem d1C_ok_087 : checkIntervalSub d1C_087 (psiDerivAtOneInt ⟨87, by decide⟩) = true := by decide +kernel
theorem d50C_ok_087 : checkIntervalSub d50C_087 (psiDerivAt1_50Int ⟨87, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_087 : checkIntervalSub gm3C_087 (gMin3Int ⟨87, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_087 : checkIntervalSub xinvC_087 (xInvSqrtTwoPiList.getD 87 (ofInt 0)) = true := by decide +kernel

def p1C_088 : Interval := { lo := 6787388961376924709764028031501, hi := 6787388961376924709764228031502 }
def d1C_088 : Interval := { lo := 12888923785417261639572612005720, hi := 12888923785417261639572812005721 }
def d50C_088 : Interval := { lo := 47424854721624, hi := 47425054721625 }
def gm3C_088 : Interval := { lo := 39219412790379558669515301627134, hi := 39219412790379558669515501627135 }
def xinvC_088 : Interval := { lo := 30433596819195007145704356572137, hi := 30433596819195007145704556572138 }
theorem p1C_ok_088 : checkIntervalSub p1C_088 (psiAtOneInt ⟨88, by decide⟩) = true := by decide +kernel
theorem d1C_ok_088 : checkIntervalSub d1C_088 (psiDerivAtOneInt ⟨88, by decide⟩) = true := by decide +kernel
theorem d50C_ok_088 : checkIntervalSub d50C_088 (psiDerivAt1_50Int ⟨88, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_088 : checkIntervalSub gm3C_088 (gMin3Int ⟨88, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_088 : checkIntervalSub xinvC_088 (xInvSqrtTwoPiList.getD 88 (ofInt 0)) = true := by decide +kernel

def p1C_089 : Interval := { lo := 7233230535793306710886128103805, hi := 7233230535793306710886328103806 }
def d1C_089 : Interval := { lo := 13488451137945179832176664778529, hi := 13488451137945179832176864778530 }
def d50C_089 : Interval := { lo := 201165834263190, hi := 201166034263191 }
def gm3C_089 : Interval := { lo := 38116747683408901386242823032471, hi := 38116747683408901386243023032472 }
def xinvC_089 : Interval := { lo := 30952418307007707771202611546633, hi := 30952418307007707771202811546634 }
theorem p1C_ok_089 : checkIntervalSub p1C_089 (psiAtOneInt ⟨89, by decide⟩) = true := by decide +kernel
theorem d1C_ok_089 : checkIntervalSub d1C_089 (psiDerivAtOneInt ⟨89, by decide⟩) = true := by decide +kernel
theorem d50C_ok_089 : checkIntervalSub d50C_089 (psiDerivAt1_50Int ⟨89, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_089 : checkIntervalSub gm3C_089 (gMin3Int ⟨89, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_089 : checkIntervalSub xinvC_089 (xInvSqrtTwoPiList.getD 89 (ofInt 0)) = true := by decide +kernel

def p1C_090 : Interval := { lo := 7697035646369105960262663219373, hi := 7697035646369105960262863219374 }
def d1C_090 : Interval := { lo := 14099145904613578130700076157879, hi := 14099145904613578130700276157880 }
def d50C_090 : Interval := { lo := 807776289387660, hi := 807776489387661 }
def gm3C_090 : Interval := { lo := 36931963498580991108815749840354, hi := 36931963498580991108815949840355 }
def xinvC_090 : Interval := { lo := 31477237731095699733411829006383, hi := 31477237731095699733412029006384 }
theorem p1C_ok_090 : checkIntervalSub p1C_090 (psiAtOneInt ⟨90, by decide⟩) = true := by decide +kernel
theorem d1C_ok_090 : checkIntervalSub d1C_090 (psiDerivAtOneInt ⟨90, by decide⟩) = true := by decide +kernel
theorem d50C_ok_090 : checkIntervalSub d50C_090 (psiDerivAt1_50Int ⟨90, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_090 : checkIntervalSub gm3C_090 (gMin3Int ⟨90, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_090 : checkIntervalSub xinvC_090 (xInvSqrtTwoPiList.getD 90 (ofInt 0)) = true := by decide +kernel

def p1C_091 : Interval := { lo := 8179044657979787561441892506511, hi := 8179044657979787561442092506512 }
def d1C_091 : Interval := { lo := 14720826839535777013990629141006, hi := 14720826839535777013990829141007 }
def d50C_091 : Interval := { lo := 3078368701403414, hi := 3078368901403415 }
def gm3C_091 : Interval := { lo := 35670302797315922727421791036712, hi := 35670302797315922727421991036713 }
def xinvC_091 : Interval := { lo := 32008159706626575323088595506363, hi := 32008159706626575323088795506364 }
theorem p1C_ok_091 : checkIntervalSub p1C_091 (psiAtOneInt ⟨91, by decide⟩) = true := by decide +kernel
theorem d1C_ok_091 : checkIntervalSub d1C_091 (psiDerivAtOneInt ⟨91, by decide⟩) = true := by decide +kernel
theorem d50C_ok_091 : checkIntervalSub d50C_091 (psiDerivAt1_50Int ⟨91, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_091 : checkIntervalSub gm3C_091 (gMin3Int ⟨91, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_091 : checkIntervalSub xinvC_091 (xInvSqrtTwoPiList.getD 91 (ofInt 0)) = true := by decide +kernel

def p1C_092 : Interval := { lo := 8679495240294395878118394204680, hi := 8679495240294395878118594204681 }
def d1C_092 : Interval := { lo := 15353323559555539917901533574958, hi := 15353323559555539917901733574959 }
def d50C_092 : Interval := { lo := 11160538023826272, hi := 11160538223826273 }
def gm3C_092 : Interval := { lo := 34336961237948780194804715518871, hi := 34336961237948780194804915518872 }
def xinvC_092 : Interval := { lo := 32545291295906350042469183836752, hi := 32545291295906350042469383836753 }
theorem p1C_ok_092 : checkIntervalSub p1C_092 (psiAtOneInt ⟨92, by decide⟩) = true := by decide +kernel
theorem d1C_ok_092 : checkIntervalSub d1C_092 (psiDerivAtOneInt ⟨92, by decide⟩) = true := by decide +kernel
theorem d50C_ok_092 : checkIntervalSub d50C_092 (psiDerivAt1_50Int ⟨92, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_092 : checkIntervalSub gm3C_092 (gMin3Int ⟨92, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_092 : checkIntervalSub xinvC_092 (xInvSqrtTwoPiList.getD 92 (ofInt 0)) = true := by decide +kernel

def p1C_093 : Interval := { lo := 9198622966143539937025031403118, hi := 9198622966143539937025231403119 }
def d1C_093 : Interval := { lo := 15996476827369894225835595558424, hi := 15996476827369894225835795558425 }
def d50C_093 : Interval := { lo := 38580643259737603, hi := 38580643459737604 }
def gm3C_093 : Interval := { lo := 32937062254515652859889389459497, hi := 32937062254515652859889589459498 }
def xinvC_093 : Interval := { lo := 33088742080354122111489543794557, hi := 33088742080354122111489743794558 }
theorem p1C_ok_093 : checkIntervalSub p1C_093 (psiAtOneInt ⟨93, by decide⟩) = true := by decide +kernel
theorem d1C_ok_093 : checkIntervalSub d1C_093 (psiDerivAtOneInt ⟨93, by decide⟩) = true := by decide +kernel
theorem d50C_ok_093 : checkIntervalSub d50C_093 (psiDerivAt1_50Int ⟨93, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_093 : checkIntervalSub gm3C_093 (gMin3Int ⟨93, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_093 : checkIntervalSub xinvC_093 (xInvSqrtTwoPiList.getD 93 (ofInt 0)) = true := by decide +kernel

def p1C_094 : Interval := { lo := 9736661900588866751671741253998, hi := 9736661900588866751671941253999 }
def d1C_094 : Interval := { lo := 16650138771037449150479834814890, hi := 16650138771037449150480034814891 }
def d50C_094 : Interval := { lo := 127439724702244874, hi := 127439724902244875 }
def gm3C_094 : Interval := { lo := 31475635290674710930839435429349, hi := 31475635290674710930839635429350 }
def xinvC_094 : Interval := { lo := 33638624235032045329255706828786, hi := 33638624235032045329255906828787 }
theorem p1C_ok_094 : checkIntervalSub p1C_094 (psiAtOneInt ⟨94, by decide⟩) = true := by decide +kernel
theorem d1C_ok_094 : checkIntervalSub d1C_094 (psiDerivAtOneInt ⟨94, by decide⟩) = true := by decide +kernel
theorem d50C_ok_094 : checkIntervalSub d50C_094 (psiDerivAt1_50Int ⟨94, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_094 : checkIntervalSub gm3C_094 (gMin3Int ⟨94, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_094 : checkIntervalSub xinvC_094 (xInvSqrtTwoPiList.getD 94 (ofInt 0)) = true := by decide +kernel

def p1C_095 : Interval := { lo := 10293845180105270787425656169675, hi := 10293845180105270787425856169676 }
def d1C_095 : Interval := { lo := 17314173047490761075762372541023, hi := 17314173047490761075762572541024 }
def d50C_095 : Interval := { lo := 403062280647177177, hi := 403062280847177178 }
def gm3C_095 : Interval := { lo := 29957597309139214546375472061132, hi := 29957597309139214546375672061133 }
def xinvC_095 : Interval := { lo := 34195052605837086680566705137232, hi := 34195052605837086680566905137233 }
theorem p1C_ok_095 : checkIntervalSub p1C_095 (psiAtOneInt ⟨95, by decide⟩) = true := by decide +kernel
theorem d1C_ok_095 : checkIntervalSub d1C_095 (psiDerivAtOneInt ⟨95, by decide⟩) = true := by decide +kernel
theorem d50C_ok_095 : checkIntervalSub d50C_095 (psiDerivAt1_50Int ⟨95, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_095 : checkIntervalSub gm3C_095 (gMin3Int ⟨95, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_095 : checkIntervalSub xinvC_095 (xInvSqrtTwoPiList.getD 95 (ofInt 0)) = true := by decide +kernel

def p1C_096 : Interval := { lo := 10870405581520677692190033774980, hi := 10870405581520677692190233774981 }
def d1C_096 : Interval := { lo := 17988454957092182211249042721859, hi := 17988454957092182211249242721860 }
def d50C_096 : Interval := { lo := 1222940541790420478, hi := 1222940541990420479 }
def gm3C_096 : Interval := { lo := 28387737300605721967122823602642, hi := 28387737300605721967123023602643 }
def xinvC_096 : Interval := { lo := 34758144789466140503150889054163, hi := 34758144789466140503151089054164 }
theorem p1C_ok_096 : checkIntervalSub p1C_096 (psiAtOneInt ⟨96, by decide⟩) = true := by decide +kernel
theorem d1C_ok_096 : checkIntervalSub d1C_096 (psiDerivAtOneInt ⟨96, by decide⟩) = true := by decide +kernel
theorem d50C_ok_096 : checkIntervalSub d50C_096 (psiDerivAt1_50Int ⟨96, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_096 : checkIntervalSub gm3C_096 (gMin3Int ⟨96, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_096 : checkIntervalSub xinvC_096 (xInvSqrtTwoPiList.getD 96 (ofInt 0)) = true := by decide +kernel

def p1C_097 : Interval := { lo := 11466576080563192379101720515030, hi := 11466576080563192379101920515031 }
def d1C_097 : Interval := { lo := 18672871515712261462204735286536, hi := 18672871515712261462204935286537 }
def d50C_097 : Interval := { lo := 3566105067130250628, hi := 3566105067330250629 }
def gm3C_097 : Interval := { lo := 26770703523433481819693446617329, hi := 26770703523433481819693646617330 }
def xinvC_097 : Interval := { lo := 35328021216271447986248135427924, hi := 35328021216271447986248335427925 }
theorem p1C_ok_097 : checkIntervalSub p1C_097 (psiAtOneInt ⟨97, by decide⟩) = true := by decide +kernel
theorem d1C_ok_097 : checkIntervalSub d1C_097 (psiDerivAtOneInt ⟨97, by decide⟩) = true := by decide +kernel
theorem d50C_ok_097 : checkIntervalSub d50C_097 (psiDerivAt1_50Int ⟨97, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_097 : checkIntervalSub gm3C_097 (gMin3Int ⟨97, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_097 : checkIntervalSub xinvC_097 (xInvSqrtTwoPiList.getD 97 (ofInt 0)) = true := by decide +kernel

def p1C_098 : Interval := { lo := 12082590400044509305894992970019, hi := 12082590400044509305895192970020 }
def d1C_098 : Interval := { lo := 19367321490272796216207175770624, hi := 19367321490272796216207375770625 }
def d50C_098 : Interval := { lo := 10011217606032812863, hi := 10011217606232812864 }
def gm3C_098 : Interval := { lo := 25110993215380177453869732235152, hi := 25110993215380177453869932235153 }
def xinvC_098 : Interval := { lo := 35904805236128941014595045394094, hi := 35904805236128941014595245394095 }
theorem p1C_ok_098 : checkIntervalSub p1C_098 (psiAtOneInt ⟨98, by decide⟩) = true := by decide +kernel
theorem d1C_ok_098 : checkIntervalSub d1C_098 (psiDerivAtOneInt ⟨98, by decide⟩) = true := by decide +kernel
theorem d50C_ok_098 : checkIntervalSub d50C_098 (psiDerivAt1_50Int ⟨98, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_098 : checkIntervalSub gm3C_098 (gMin3Int ⟨98, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_098 : checkIntervalSub xinvC_098 (xInvSqrtTwoPiList.getD 98 (ofInt 0)) = true := by decide +kernel

def p1C_099 : Interval := { lo := 12718683547864397036258049100782, hi := 12718683547864397036258249100783 }
def d1C_099 : Interval := { lo := 20071715403186334854025884051884, hi := 20071715403186334854026084051885 }
def d50C_099 : Interval := { lo := 27101489602310630382, hi := 27101489602510630383 }
def gm3C_099 : Interval := { lo := 23412944530774806774098300143258, hi := 23412944530774806774098500143259 }
def xinvC_099 : Interval := { lo := 36488623207448110787190088408632, hi := 36488623207448110787190288408633 }
theorem p1C_ok_099 : checkIntervalSub p1C_099 (psiAtOneInt ⟨99, by decide⟩) = true := by decide +kernel
theorem d1C_ok_099 : checkIntervalSub d1C_099 (psiDerivAtOneInt ⟨99, by decide⟩) = true := by decide +kernel
theorem d50C_ok_099 : checkIntervalSub d50C_099 (psiDerivAt1_50Int ⟨99, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_099 : checkIntervalSub gm3C_099 (gMin3Int ⟨99, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_099 : checkIntervalSub xinvC_099 (xInvSqrtTwoPiList.getD 99 (ofInt 0)) = true := by decide +kernel

def p1C_100 : Interval := { lo := 13375092345156282305031252595896, hi := 13375092345156282305031452595897 }
def d1C_100 : Interval := { lo := 20785975510642452291349836249520, hi := 20785975510642452291350036249521 }
def d50C_100 : Interval := { lo := 70857519929582972151, hi := 70857519929782972152 }
def gm3C_100 : Interval := { lo := 21680730469985022570497468281216, hi := 21680730469985022570497668281217 }
def xinvC_100 : Interval := { lo := 37079604589458313317731082871201, hi := 37079604589458313317731282871202 }
theorem p1C_ok_100 : checkIntervalSub p1C_100 (psiAtOneInt ⟨100, by decide⟩) = true := by decide +kernel
theorem d1C_ok_100 : checkIntervalSub d1C_100 (psiDerivAtOneInt ⟨100, by decide⟩) = true := by decide +kernel
theorem d50C_ok_100 : checkIntervalSub d50C_100 (psiDerivAt1_50Int ⟨100, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_100 : checkIntervalSub gm3C_100 (gMin3Int ⟨100, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_100 : checkIntervalSub xinvC_100 (xInvSqrtTwoPiList.getD 100 (ofInt 0)) = true := by decide +kernel

def p1C_101 : Interval := { lo := 14052055945010796725025771919411, hi := 14052055945010796725025971919412 }
def d1C_101 : Interval := { lo := 21510035759239704713300124694890, hi := 21510035759239704713300324694891 }
def d50C_101 : Interval := { lo := 179185968498560294381, hi := 179185968498760294382 }
def gm3C_101 : Interval := { lo := 19918354582397906947533859248304, hi := 19918354582397906947534059248305 }
def xinvC_101 : Interval := { lo := 37677882037913086249883694549358, hi := 37677882037913086249883894549359 }
theorem p1C_ok_101 : checkIntervalSub p1C_101 (psiAtOneInt ⟨101, by decide⟩) = true := by decide +kernel
theorem d1C_ok_101 : checkIntervalSub d1C_101 (psiDerivAtOneInt ⟨101, by decide⟩) = true := by decide +kernel
theorem d50C_ok_101 : checkIntervalSub d50C_101 (psiDerivAt1_50Int ⟨101, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_101 : checkIntervalSub gm3C_101 (gMin3Int ⟨101, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_101 : checkIntervalSub xinvC_101 (xInvSqrtTwoPiList.getD 101 (ofInt 0)) = true := by decide +kernel

def p1C_102 : Interval := { lo := 14749816342314768483368906122728, hi := 14749816342314768483369106122729 }
def d1C_102 : Interval := { lo := 22243841725041327243492970534178, hi := 22243841725041327243493170534179 }
def d50C_102 : Interval := { lo := 438888103445323796869, hi := 438888103445523796870 }
def gm3C_102 : Interval := { lo := 18129648238959747141294348501801, hi := 18129648238959747141294548501802 }
def xinvC_102 : Interval := { lo := 38283591504361086174982301403640, hi := 38283591504361086174982501403641 }
theorem p1C_ok_102 : checkIntervalSub p1C_102 (psiAtOneInt ⟨102, by decide⟩) = true := by decide +kernel
theorem d1C_ok_102 : checkIntervalSub d1C_102 (psiDerivAtOneInt ⟨102, by decide⟩) = true := by decide +kernel
theorem d50C_ok_102 : checkIntervalSub d50C_102 (psiDerivAt1_50Int ⟨102, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_102 : checkIntervalSub gm3C_102 (gMin3Int ⟨102, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_102 : checkIntervalSub xinvC_102 (xInvSqrtTwoPiList.getD 102 (ofInt 0)) = true := by decide +kernel

def p1C_103 : Interval := { lo := 15468618875329530327061995737356, hi := 15468618875329530327062195737357 }
def d1C_103 : Interval := { lo := 22987350538742408683787424909771, hi := 22987350538742408683787624909772 }
def d50C_103 : Interval := { lo := 1042585147391209757636, hi := 1042585147391409757637 }
def gm3C_103 : Interval := { lo := 16318269285274409328048481470207, hi := 16318269285274409328048681470208 }
def xinvC_103 : Interval := { lo := 38896872339139686099144640843602, hi := 38896872339139686099144840843603 }
theorem p1C_ok_103 : checkIntervalSub p1C_103 (psiAtOneInt ⟨103, by decide⟩) = true := by decide +kernel
theorem d1C_ok_103 : checkIntervalSub d1C_103 (psiDerivAtOneInt ⟨103, by decide⟩) = true := by decide +kernel
theorem d50C_ok_103 : checkIntervalSub d50C_103 (psiDerivAt1_50Int ⟨103, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_103 : checkIntervalSub gm3C_103 (gMin3Int ⟨103, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_103 : checkIntervalSub xinvC_103 (xInvSqrtTwoPiList.getD 103 (ofInt 0)) = true := by decide +kernel

def p1C_104 : Interval := { lo := 16208712719706398606881404313426, hi := 16208712719706398606881604313427 }
def d1C_104 : Interval := { lo := 23740530800275956040984082148203, hi := 23740530800275956040984282148204 }
def d50C_104 : Interval := { lo := 2405053620180886750039, hi := 2405053620181086750040 }
def gm3C_104 : Interval := { lo := 14487701901074647502508521935659, hi := 14487701901074647502508721935660 }
def xinvC_104 : Interval := { lo := 39517867398255123758202104050103, hi := 39517867398255123758202304050104 }
theorem p1C_ok_104 : checkIntervalSub p1C_104 (psiAtOneInt ⟨104, by decide⟩) = true := by decide +kernel
theorem d1C_ok_104 : checkIntervalSub d1C_104 (psiDerivAtOneInt ⟨104, by decide⟩) = true := by decide +kernel
theorem d50C_ok_104 : checkIntervalSub d50C_104 (psiDerivAt1_50Int ⟨104, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_104 : checkIntervalSub gm3C_104 (gMin3Int ⟨104, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_104 : checkIntervalSub xinvC_104 (xInvSqrtTwoPiList.getD 104 (ofInt 0)) = true := by decide +kernel

def p1C_105 : Interval := { lo := 16970351375700423882231635012455, hi := 16970351375700423882231835012456 }
def d1C_105 : Interval := { lo := 24503362485854107971728934563737, hi := 24503362485854107971729134563738 }
def d50C_105 : Interval := { lo := 5394040243658359367810, hi := 5394040243658559367811 }
def gm3C_105 : Interval := { lo := 12641257506349510473469400920851, hi := 12641257506349510473469600920852 }
def xinvC_105 : Interval := { lo := 40146723154321389742057762993396, hi := 40146723154321389742057962993397 }
theorem p1C_ok_105 : checkIntervalSub p1C_105 (psiAtOneInt ⟨105, by decide⟩) = true := by decide +kernel
theorem d1C_ok_105 : checkIntervalSub d1C_105 (psiDerivAtOneInt ⟨105, by decide⟩) = true := by decide +kernel
theorem d50C_ok_105 : checkIntervalSub d50C_105 (psiDerivAt1_50Int ⟨105, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_105 : checkIntervalSub gm3C_105 (gMin3Int ⟨105, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_105 : checkIntervalSub xinvC_105 (xInvSqrtTwoPiList.getD 105 (ofInt 0)) = true := by decide +kernel

def p1C_106 : Interval := { lo := 17753793149397540509703822231932, hi := 17753793149397540509704022231933 }
def d1C_106 : Interval := { lo := 25275836850137683808693229666334, hi := 25275836850137683808693429666335 }
def d50C_106 : Interval := { lo := 11775385017138885820688, hi := 11775385017139085820689 }
def gm3C_106 : Interval := { lo := 10782076568377880672807500143406, hi := 10782076568377880672807700143407 }
def xinvC_106 : Interval := { lo := 40783589811738818349911583197113, hi := 40783589811738818349911783197114 }
theorem p1C_ok_106 : checkIntervalSub p1C_106 (psiAtOneInt ⟨106, by decide⟩) = true := by decide +kernel
theorem d1C_ok_106 : checkIntervalSub d1C_106 (psiDerivAtOneInt ⟨106, by decide⟩) = true := by decide +kernel
theorem d50C_ok_106 : checkIntervalSub d50C_106 (psiDerivAt1_50Int ⟨106, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_106 : checkIntervalSub gm3C_106 (gMin3Int ⟨106, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_106 : checkIntervalSub xinvC_106 (xInvSqrtTwoPiList.getD 106 (ofInt 0)) = true := by decide +kernel

def p1C_107 : Interval := { lo := 18559301628816430071883861247263, hi := 18559301628816430071884061247264 }
def d1C_107 : Interval := { lo := 26057956325951003741663711792413, hi := 26057956325951003741663911792414 }
def d50C_107 : Interval := { lo := 25048341542890320072521, hi := 25048341542890520072522 }
def gm3C_107 : Interval := { lo := 8913131177269252095070611936766, hi := 8913131177269252095070811936767 }
def xinvC_107 : Interval := { lo := 41428621426302624247609683147031, hi := 41428621426302624247609883147032 }
theorem p1C_ok_107 : checkIntervalSub p1C_107 (psiAtOneInt ⟨107, by decide⟩) = true := by decide +kernel
theorem d1C_ok_107 : checkIntervalSub d1C_107 (psiDerivAtOneInt ⟨107, by decide⟩) = true := by decide +kernel
theorem d50C_ok_107 : checkIntervalSub d50C_107 (psiDerivAt1_50Int ⟨107, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_107 : checkIntervalSub gm3C_107 (gMin3Int ⟨107, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_107 : checkIntervalSub xinvC_107 (xInvSqrtTwoPiList.getD 107 (ofInt 0)) = true := by decide +kernel

def p1C_108 : Interval := { lo := 19387146155786011006495456494530, hi := 19387146155786011006495656494531 }
def d1C_108 : Interval := { lo := 26849734423708112946845832840492, hi := 26849734423708112946846032840493 }
def d50C_108 : Interval := { lo := 51972620216079631505562, hi := 51972620216079831505563 }
def gm3C_108 : Interval := { lo := 7037228270269163770983959469647, hi := 7037228270269163770984159469648 }
def xinvC_108 : Interval := { lo := 42081976029441446995600661805981, hi := 42081976029441446995600861805982 }
theorem p1C_ok_108 : checkIntervalSub p1C_108 (psiAtOneInt ⟨108, by decide⟩) = true := by decide +kernel
theorem d1C_ok_108 : checkIntervalSub d1C_108 (psiDerivAtOneInt ⟨108, by decide⟩) = true := by decide +kernel
theorem d50C_ok_108 : checkIntervalSub d50C_108 (psiDerivAt1_50Int ⟨108, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_108 : checkIntervalSub gm3C_108 (gMin3Int ⟨108, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_108 : checkIntervalSub xinvC_108 (xInvSqrtTwoPiList.getD 108 (ofInt 0)) = true := by decide +kernel

def p1C_109 : Interval := { lo := 20237602294533604246679709407420, hi := 20237602294533604246679909407421 }
def d1C_109 : Interval := { lo := 27651195632489749691547101479888, hi := 27651195632489749691547301479889 }
def d50C_109 : Interval := { lo := 105290593656638873542429, hi := 105290593656639073542430 }
def gm3C_109 : Interval := { lo := 5157013396997811121341793331853, hi := 5157013396997811121341993331854 }
def xinvC_109 : Interval := { lo := 42743815757296358350708406421540, hi := 42743815757296358350708606421541 }
theorem p1C_ok_109 : checkIntervalSub p1C_109 (psiAtOneInt ⟨109, by decide⟩) = true := by decide +kernel
theorem d1C_ok_109 : checkIntervalSub d1C_109 (psiDerivAtOneInt ⟨109, by decide⟩) = true := by decide +kernel
theorem d50C_ok_109 : checkIntervalSub d50C_109 (psiDerivAt1_50Int ⟨109, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_109 : checkIntervalSub gm3C_109 (gMin3Int ⟨109, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_109 : checkIntervalSub xinvC_109 (xInvSqrtTwoPiList.getD 109 (ofInt 0)) = true := by decide +kernel

def p1C_110 : Interval := { lo := 21110952297948522389199604483208, hi := 21110952297948522389199804483209 }
def d1C_110 : Interval := { lo := 28462375324506149513706759226365, hi := 28462375324506149513706959226366 }
def d50C_110 : Interval := { lo := 208464109930084435839773, hi := 208464109930084635839774 }
def gm3C_110 : Interval := { lo := 3274974928928896758189175978050, hi := 3274974928928896758189375978051 }
def xinvC_110 : Interval := { lo := 43414306984861791422876382992859, hi := 43414306984861791422876582992860 }
theorem p1C_ok_110 : checkIntervalSub p1C_110 (psiAtOneInt ⟨110, by decide⟩) = true := by decide +kernel
theorem d1C_ok_110 : checkIntervalSub d1C_110 (psiDerivAtOneInt ⟨110, by decide⟩) = true := by decide +kernel
theorem d50C_ok_110 : checkIntervalSub d50C_110 (psiDerivAt1_50Int ⟨110, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_110 : checkIntervalSub gm3C_110 (gMin3Int ⟨110, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_110 : checkIntervalSub xinvC_110 (xInvSqrtTwoPiList.getD 110 (ofInt 0)) = true := by decide +kernel

def p1C_111 : Interval := { lo := 22007485572512008547931455689979, hi := 22007485572512008547931655689980 }
def d1C_111 : Interval := { lo := 29283319664497612596836590934102, hi := 29283319664497612596836790934103 }
def d50C_111 : Interval := { lo := 403727378018310626899614, hi := 403727378018310826899615 }
def gm3C_111 : Interval := { lo := 1393448626772813664543213257848, hi := 1393448626772813664543413257849 }
def xinvC_111 : Interval := { lo := 44093620465421506509151832940115, hi := 44093620465421506509152032940116 }
theorem p1C_ok_111 : checkIntervalSub p1C_111 (psiAtOneInt ⟨111, by decide⟩) = true := by decide +kernel
theorem d1C_ok_111 : checkIntervalSub d1C_111 (psiDerivAtOneInt ⟨111, by decide⟩) = true := by decide +kernel
theorem d50C_ok_111 : checkIntervalSub d50C_111 (psiDerivAt1_50Int ⟨111, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_111 : checkIntervalSub gm3C_111 (gMin3Int ⟨111, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_111 : checkIntervalSub xinvC_111 (xInvSqrtTwoPiList.getD 111 (ofInt 0)) = true := by decide +kernel

def p1C_112 : Interval := { lo := 22927499142907941313529969726779, hi := 22927499142907941313530169726780 }
def d1C_112 : Interval := { lo := 30114085525461244187125049790421, hi := 30114085525461244187125249790422 }
def d50C_112 : Interval := { lo := 765474528845607465467388, hi := 765474528845607665467389 }
def gm3C_112 : Interval := { lo := -485377510990681335145613141273, hi := -485377510990681335145413141272 }
def xinvC_112 : Interval := { lo := 44781931475525058881338215999256, hi := 44781931475525058881338415999257 }
theorem p1C_ok_112 : checkIntervalSub p1C_112 (psiAtOneInt ⟨112, by decide⟩) = true := by decide +kernel
theorem d1C_ok_112 : checkIntervalSub d1C_112 (psiDerivAtOneInt ⟨112, by decide⟩) = true := by decide +kernel
theorem d50C_ok_112 : checkIntervalSub d50C_112 (psiDerivAt1_50Int ⟨112, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_112 : checkIntervalSub gm3C_112 (gMin3Int ⟨112, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_112 : checkIntervalSub xinvC_112 (xInvSqrtTwoPiList.getD 112 (ofInt 0)) = true := by decide +kernel

def p1C_113 : Interval := { lo := 23871298117350274066918364671185, hi := 23871298117350274066918564671186 }
def d1C_113 : Interval := { lo := 30954740411947017463550304855035, hi := 30954740411947017463550504855036 }
def d50C_113 : Interval := { lo := 1422041853957507074509258, hi := 1422041853957507274509259 }
def gm3C_113 : Interval := { lo := -2359458186363334900571750604753, hi := -2359458186363334900571550604752 }
def xinvC_113 : Interval := { lo := 45479419965763325285153750832519, hi := 45479419965763325285153950832520 }
theorem p1C_ok_113 : checkIntervalSub p1C_113 (psiAtOneInt ⟨113, by decide⟩) = true := by decide +kernel
theorem d1C_ok_113 : checkIntervalSub d1C_113 (psiDerivAtOneInt ⟨113, by decide⟩) = true := by decide +kernel
theorem d50C_ok_113 : checkIntervalSub d50C_113 (psiDerivAt1_50Int ⟨113, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_113 : checkIntervalSub gm3C_113 (gMin3Int ⟨113, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_113 : checkIntervalSub xinvC_113 (xInvSqrtTwoPiList.getD 113 (ofInt 0)) = true := by decide +kernel

def p1C_114 : Interval := { lo := 24839196154683468265332361403505, hi := 24839196154683468265332561403506 }
def d1C_114 : Interval := { lo := 31805362392037971291726887693884, hi := 31805362392037971291727087693885 }
def d50C_114 : Interval := { lo := 2590421726023102295566631, hi := 2590421726023102495566632 }
def gm3C_114 : Interval := { lo := -4226885586708158624878521518300, hi := -4226885586708158624878321518299 }
def xinvC_114 : Interval := { lo := 46186270717615528150765467341396, hi := 46186270717615528150765667341397 }
theorem p1C_ok_114 : checkIntervalSub p1C_114 (psiAtOneInt ⟨114, by decide⟩) = true := by decide +kernel
theorem d1C_ok_114 : checkIntervalSub d1C_114 (psiDerivAtOneInt ⟨114, by decide⟩) = true := by decide +kernel
theorem d50C_ok_114 : checkIntervalSub d50C_114 (psiDerivAt1_50Int ⟨114, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_114 : checkIntervalSub gm3C_114 (gMin3Int ⟨114, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_114 : checkIntervalSub xinvC_114 (xInvSqrtTwoPiList.getD 114 (ofInt 0)) = true := by decide +kernel

def p1C_115 : Interval := { lo := 25831515934331825558746328330210, hi := 25831515934331825558746528330211 }
def d1C_115 : Interval := { lo := 32666040039016675213823871745527, hi := 32666040039016675213824071745528 }
def d50C_115 : Interval := { lo := 4630492315979184941737028, hi := 4630492315979185141737029 }
def gm3C_115 : Interval := { lo := -6085884068718650591257845422053, hi := -6085884068718650591257645422052 }
def xinvC_115 : Interval := { lo := 46902673506654922946993558397690, hi := 46902673506654922946993758397691 }
theorem p1C_ok_115 : checkIntervalSub p1C_115 (psiAtOneInt ⟨115, by decide⟩) = true := by decide +kernel
theorem d1C_ok_115 : checkIntervalSub d1C_115 (psiDerivAtOneInt ⟨115, by decide⟩) = true := by decide +kernel
theorem d50C_ok_115 : checkIntervalSub d50C_115 (psiDerivAt1_50Int ⟨115, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_115 : checkIntervalSub gm3C_115 (gMin3Int ⟨115, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_115 : checkIntervalSub xinvC_115 (xInvSqrtTwoPiList.getD 115 (ofInt 0)) = true := by decide +kernel

def p1C_116 : Interval := { lo := 26848589630193181170148637168022, hi := 26848589630193181170148837168023 }
def d1C_116 : Interval := { lo := 33536872383621877426558507299543, hi := 33536872383621877426558707299544 }
def d50C_116 : Interval := { lo := 8128121259363688343198204, hi := 8128121259363688543198205 }
def gm3C_116 : Interval := { lo := -7934804787220657051343068269379, hi := -7934804787220657051342868269378 }
def xinvC_116 : Interval := { lo := 47628823272415942162217950012574, hi := 47628823272415942162218150012575 }
theorem p1C_ok_116 : checkIntervalSub p1C_116 (psiAtOneInt ⟨116, by decide⟩) = true := by decide +kernel
theorem d1C_ok_116 : checkIntervalSub d1C_116 (psiDerivAtOneInt ⟨116, by decide⟩) = true := by decide +kernel
theorem d50C_ok_116 : checkIntervalSub d50C_116 (psiDerivAt1_50Int ⟨116, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_116 : checkIntervalSub gm3C_116 (gMin3Int ⟨116, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_116 : checkIntervalSub xinvC_116 (xInvSqrtTwoPiList.getD 116 (ofInt 0)) = true := by decide +kernel

def p1C_117 : Interval := { lo := 27890759389592400804042667485304, hi := 27890759389592400804042867485305 }
def d1C_117 : Interval := { lo := 34417968877714381955629916909091, hi := 34417968877714381955630116909092 }
def d50C_117 : Interval := { lo := 14020178267789660154774612, hi := 14020178267789660354774613 }
def gm3C_117 : Interval := { lo := -9772120308461859083716270724581, hi := -9772120308461859083716070724580 }
def xinvC_117 : Interval := { lo := 48364920295242180818746785348209, hi := 48364920295242180818746985348210 }
theorem p1C_ok_117 : checkIntervalSub p1C_117 (psiAtOneInt ⟨117, by decide⟩) = true := by decide +kernel
theorem d1C_ok_117 : checkIntervalSub d1C_117 (psiDerivAtOneInt ⟨117, by decide⟩) = true := by decide +kernel
theorem d50C_ok_117 : checkIntervalSub d50C_117 (psiDerivAt1_50Int ⟨117, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_117 : checkIntervalSub gm3C_117 (gMin3Int ⟨117, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_117 : checkIntervalSub xinvC_117 (xInvSqrtTwoPiList.getD 117 (ofInt 0)) = true := by decide +kernel

def p1C_118 : Interval := { lo := 28958377818430993626037227946503, hi := 28958377818430993626037427946504 }
def d1C_118 : Interval := { lo := 35309449370098641282070687561216, hi := 35309449370098641282070887561217 }
def d50C_118 : Interval := { lo := 23779260088448813679616036, hi := 23779260088448813879616037 }
def gm3C_118 : Interval := { lo := -11596419242045158743959421331639, hi := -11596419242045158743959221331638 }
def xinvC_118 : Interval := { lo := 49111170380452229663641535653991, hi := 49111170380452229663641735653992 }
theorem p1C_ok_118 : checkIntervalSub p1C_118 (psiAtOneInt ⟨118, by decide⟩) = true := by decide +kernel
theorem d1C_ok_118 : checkIntervalSub d1C_118 (psiDerivAtOneInt ⟨118, by decide⟩) = true := by decide +kernel
theorem d50C_ok_118 : checkIntervalSub d50C_118 (psiDerivAt1_50Int ⟨118, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_118 : checkIntervalSub gm3C_118 (gMin3Int ⟨118, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_118 : checkIntervalSub xinvC_118 (xInvSqrtTwoPiList.getD 118 (ofInt 0)) = true := by decide +kernel

def p1C_119 : Interval := { lo := 30051808473691347413140108509285, hi := 30051808473691347413140308509286 }
def d1C_119 : Interval := { lo := 36211444095185342264123181431792, hi := 36211444095185342264123381431793 }
def d50C_119 : Interval := { lo := 39681983349582994488594261, hi := 39681983349582994688594262 }
def gm3C_119 : Interval := { lo := -13406400920712786014888758502957, hi := -13406400920712786014888558502956 }
def xinvC_119 : Interval := { lo := 49867785050179084742493157491797, hi := 49867785050179084742493357491798 }
theorem p1C_ok_119 : checkIntervalSub p1C_119 (psiAtOneInt ⟨119, by decide⟩) = true := by decide +kernel
theorem d1C_ok_119 : checkIntervalSub d1C_119 (psiDerivAtOneInt ⟨119, by decide⟩) = true := by decide +kernel
theorem d50C_ok_119 : checkIntervalSub d50C_119 (psiDerivAt1_50Int ⟨119, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_119 : checkIntervalSub gm3C_119 (gMin3Int ⟨119, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_119 : checkIntervalSub xinvC_119 (xInvSqrtTwoPiList.getD 119 (ofInt 0)) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.PsiCache_01

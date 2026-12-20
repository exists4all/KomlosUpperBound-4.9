import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.Cert.PsiIntervals
import Main.Numeric.Cert.ZColTheory

namespace KomlosConjecture.Numeric.Cert.PsiCache_02

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.PsiIntervals
open KomlosConjecture.Numeric.Cert.ZColTheory

def p1C_120 : Interval := { lo := 31171426364478012214525836207459, hi := 31171426364478012214526036207460 }
def d1C_120 : Interval := { lo := 37124093675129527016335279123571, hi := 37124093675129527016335479123572 }
def d50C_120 : Interval := { lo := 65192219381563315456473148, hi := 65192219381563315656473149 }
def gm3C_120 : Interval := { lo := -15200870152747764441808973823286, hi := -15200870152747764441808773823285 }
def xinvC_120 : Interval := { lo := 50634981743258762969300746068594, hi := 50634981743258762969300946068595 }
theorem p1C_ok_120 : checkIntervalSub p1C_120 (psiAtOneInt ⟨120, by decide⟩) = true := by decide +kernel
theorem d1C_ok_120 : checkIntervalSub d1C_120 (psiDerivAtOneInt ⟨120, by decide⟩) = true := by decide +kernel
theorem d50C_ok_120 : checkIntervalSub d50C_120 (psiDerivAt1_50Int ⟨120, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_120 : checkIntervalSub gm3C_120 (gMin3Int ⟨120, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_120 : checkIntervalSub xinvC_120 (xInvSqrtTwoPiList.getD 120 (ofInt 0)) = true := by decide +kernel

def p1C_121 : Interval := { lo := 32317618462804485307403407592795, hi := 32317618462804485307403607592796 }
def d1C_121 : Interval := { lo := 38047549136037724359692356747358, hi := 38047549136037724359692556747359 }
def d50C_121 : Interval := { lo := 105499787193243418535728628, hi := 105499787193243418735728629 }
def gm3C_121 : Interval := { lo := -16978732067789297918049033571211, hi := -16978732067789297918048833571210 }
def xinvC_121 : Interval := { lo := 51412984023564915537330976738022, hi := 51412984023564915537331176738023 }
theorem p1C_ok_121 : checkIntervalSub p1C_121 (psiAtOneInt ⟨121, by decide⟩) = true := by decide +kernel
theorem d1C_ok_121 : checkIntervalSub d1C_121 (psiDerivAtOneInt ⟨121, by decide⟩) = true := by decide +kernel
theorem d50C_ok_121 : checkIntervalSub d50C_121 (psiDerivAt1_50Int ⟨121, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_121 : checkIntervalSub gm3C_121 (gMin3Int ⟨121, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_121 : checkIntervalSub xinvC_121 (xInvSqrtTwoPiList.getD 121 (ofInt 0)) = true := by decide +kernel

def p1C_122 : Interval := { lo := 33490784225362443704235602507147, hi := 33490784225362443704235802507148 }
def d1C_122 : Interval := { lo := 38981971938805444532498485632307, hi := 38981971938805444532498685632308 }
def d50C_122 : Interval := { lo := 168265999241754534990983397, hi := 168265999241754535190983398 }
def gm3C_122 : Interval := { lo := -18738987073320776426775992357380, hi := -18738987073320776426775792357379 }
def xinvC_122 : Interval := { lo := 52202021797208744028311990821201, hi := 52202021797208744028312190821202 }
theorem p1C_ok_122 : checkIntervalSub p1C_122 (psiAtOneInt ⟨122, by decide⟩) = true := by decide +kernel
theorem d1C_ok_122 : checkIntervalSub d1C_122 (psiDerivAtOneInt ⟨122, by decide⟩) = true := by decide +kernel
theorem d50C_ok_122 : checkIntervalSub d50C_122 (psiDerivAt1_50Int ⟨122, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_122 : checkIntervalSub gm3C_122 (gMin3Int ⟨122, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_122 : checkIntervalSub xinvC_122 (xInvSqrtTwoPiList.getD 122 (ofInt 0)) = true := by decide +kernel

def p1C_123 : Interval := { lo := 34691336127541677955699577837419, hi := 34691336127541677955699777837420 }
def d1C_123 : Interval := { lo := 39927534025122555587583896096412, hi := 39927534025122555587584096096413 }
def d50C_123 : Interval := { lo := 264640117604484029773536398, hi := 264640117604484029973536399 }
def gm3C_123 : Interval := { lo := -20480725935947130526886495780013, hi := -20480725935947130526886295780012 }
def xinvC_123 : Interval := { lo := 53002331539047484354878447962710, hi := 53002331539047484354878647962711 }
theorem p1C_ok_123 : checkIntervalSub p1C_123 (psiAtOneInt ⟨123, by decide⟩) = true := by decide +kernel
theorem d1C_ok_123 : checkIntervalSub d1C_123 (psiDerivAtOneInt ⟨123, by decide⟩) = true := by decide +kernel
theorem d50C_ok_123 : checkIntervalSub d50C_123 (psiDerivAt1_50Int ⟨123, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_123 : checkIntervalSub gm3C_123 (gMin3Int ⟨123, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_123 : checkIntervalSub xinvC_123 (xInvSqrtTwoPiList.getD 123 (ofInt 0)) = true := by decide +kernel

def p1C_124 : Interval := { lo := 35919700211003440245396637078658, hi := 35919700211003440245396837078659 }
def d1C_124 : Interval := { lo := 40884417879167929590339513479705, hi := 40884417879167929590339713479706 }
def d50C_124 : Interval := { lo := 410625188363949834369704001, hi := 410625188363949834569704002 }
def gm3C_124 : Interval := { lo := -22203124998797682419292719347407, hi := -22203124998797682419292519347406 }
def xinvC_124 : Interval := { lo := 53814156528970235333625717437191, hi := 53814156528970235333625917437192 }
theorem p1C_ok_124 : checkIntervalSub p1C_124 (psiAtOneInt ⟨124, by decide⟩) = true := by decide +kernel
theorem d1C_ok_124 : checkIntervalSub d1C_124 (psiDerivAtOneInt ⟨124, by decide⟩) = true := by decide +kernel
theorem d50C_ok_124 : checkIntervalSub d50C_124 (psiDerivAt1_50Int ⟨124, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_124 : checkIntervalSub gm3C_124 (gMin3Int ⟨124, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_124 : checkIntervalSub xinvC_124 (xInvSqrtTwoPiList.getD 124 (ofInt 0)) = true := by decide +kernel

def p1C_125 : Interval := { lo := 37176316646147863644857862649970, hi := 37176316646147863644858062649971 }
def d1C_125 : Interval := { lo := 41852816605505802512928061129439, hi := 41852816605505802512928261129440 }
def d50C_125 : Interval := { lo := 628887737286194407350648910, hi := 628887737286194407550648911 }
def gm3C_125 : Interval := { lo := -23905441543938879564685260352249, hi := -23905441543938879564685060352248 }
def xinvC_125 : Interval := { lo := 54637747098457084152644686469274, hi := 54637747098457084152644886469275 }
theorem p1C_ok_125 : checkIntervalSub p1C_125 (psiAtOneInt ⟨125, by decide⟩) = true := by decide +kernel
theorem d1C_ok_125 : checkIntervalSub d1C_125 (psiDerivAtOneInt ⟨125, by decide⟩) = true := by decide +kernel
theorem d50C_ok_125 : checkIntervalSub d50C_125 (psiDerivAt1_50Int ⟨125, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_125 : checkIntervalSub gm3C_125 (gMin3Int ⟨125, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_125 : checkIntervalSub xinvC_125 (xInvSqrtTwoPiList.getD 125 (ofInt 0)) = true := by decide +kernel

def p1C_126 : Interval := { lo := 38461640310857870016922326548806, hi := 38461640310857870016922526548807 }
def d1C_126 : Interval := { lo := 42832934023694079648175272754485, hi := 42832934023694079648175472754486 }
def d50C_126 : Interval := { lo := 951123166789482860975365258, hi := 951123166789482861175365259 }
def gm3C_126 : Interval := { lo := -25587009306527811192947066058074, hi := -25587009306527811192946866058073 }
def xinvC_126 : Interval := { lo := 55473360887936441713547144100364, hi := 55473360887936441713547344100365 }
theorem p1C_ok_126 : checkIntervalSub p1C_126 (psiAtOneInt ⟨126, by decide⟩) = true := by decide +kernel
theorem d1C_ok_126 : checkIntervalSub d1C_126 (psiDerivAtOneInt ⟨126, by decide⟩) = true := by decide +kernel
theorem d50C_ok_126 : checkIntervalSub d50C_126 (psiDerivAt1_50Int ⟨126, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_126 : checkIntervalSub gm3C_126 (gMin3Int ⟨126, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_126 : checkIntervalSub xinvC_126 (xInvSqrtTwoPiList.getD 126 (ofInt 0)) = true := by decide +kernel

def p1C_127 : Interval := { lo := 39776141386947896821089493893359, hi := 39776141386947896821089693893360 }
def d1C_127 : Interval := { lo := 43824984780118945549219680280359, hi := 43824984780118945549219880280360 }
def d50C_127 : Interval := { lo := 1421106996629559662669991330, hi := 1421106996629559662869991331 }
def gm3C_127 : Interval := { lo := -27247234145553704243570580171958, hi := -27247234145553704243570380171957 }
def xinvC_127 : Interval := { lo := 56321263115496378062109931990736, hi := 56321263115496378062110131990737 }
theorem p1C_ok_127 : checkIntervalSub p1C_127 (psiAtOneInt ⟨127, by decide⟩) = true := by decide +kernel
theorem d1C_ok_127 : checkIntervalSub d1C_127 (psiDerivAtOneInt ⟨127, by decide⟩) = true := by decide +kernel
theorem d50C_ok_127 : checkIntervalSub d50C_127 (psiDerivAt1_50Int ⟨127, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_127 : checkIntervalSub gm3C_127 (gMin3Int ⟨127, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_127 : checkIntervalSub xinvC_127 (xInvSqrtTwoPiList.getD 127 (ofInt 0)) = true := by decide +kernel

def p1C_128 : Interval := { lo := 41120305975796180549520142885367, hi := 41120305975796180549520342885368 }
def d1C_128 : Interval := { lo := 44829194477580269362181847515721, hi := 44829194477580269362182047515722 }
def d50C_128 : Interval := { lo := 2098580805003458955159903421, hi := 2098580805003458955359903422 }
def gm3C_128 : Interval := { lo := -28885589874374216542995797153819, hi := -28885589874374216542995597153818 }
def xinvC_128 : Interval := { lo := 57181726857538683838058835257261, hi := 57181726857538683838059035257262 }
theorem p1C_ok_128 : checkIntervalSub p1C_128 (psiAtOneInt ⟨128, by decide⟩) = true := by decide +kernel
theorem d1C_ok_128 : checkIntervalSub d1C_128 (psiDerivAtOneInt ⟨128, by decide⟩) = true := by decide +kernel
theorem d50C_ok_128 : checkIntervalSub d50C_128 (psiDerivAt1_50Int ⟨128, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_128 : checkIntervalSub gm3C_128 (gMin3Int ⟨128, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_128 : checkIntervalSub xinvC_128 (xInvSqrtTwoPiList.getD 128 (ofInt 0)) = true := by decide +kernel

def p1C_129 : Interval := { lo := 42494636734694590255149174317160, hi := 42494636734694590255149374317161 }
def d1C_129 : Interval := { lo := 45845799823168154147555282339871, hi := 45845799823168154147555482339872 }
def d50C_129 : Interval := { lo := 3064140184906706743028050733, hi := 3064140184906706743228050734 }
def gm3C_129 : Interval := { lo := -30501614252831830499694144975714, hi := -30501614252831830499693944975713 }
def xinvC_129 : Interval := { lo := 58055033341999531491260707229257, hi := 58055033341999531491260907229258 }
theorem p1C_ok_129 : checkIntervalSub p1C_129 (psiAtOneInt ⟨129, by decide⟩) = true := by decide +kernel
theorem d1C_ok_129 : checkIntervalSub d1C_129 (psiDerivAtOneInt ⟨129, by decide⟩) = true := by decide +kernel
theorem d50C_ok_129 : checkIntervalSub d50C_129 (psiDerivAt1_50Int ⟨129, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_129 : checkIntervalSub gm3C_129 (gMin3Int ⟨129, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_129 : checkIntervalSub xinvC_129 (xInvSqrtTwoPiList.getD 129 (ofInt 0)) = true := by decide +kernel

def p1C_130 : Interval := { lo := 43899653535510476946408848665299, hi := 43899653535510476946409048665300 }
def d1C_130 : Interval := { lo := 46875048794992337005317732527938, hi := 46875048794992337005317932527939 }
def d50C_130 : Interval := { lo := 4425309442448173788920070965, hi := 4425309442448173789120070966 }
def gm3C_130 : Interval := { lo := -32094905141510471229101147895991, hi := -32094905141510471229100947895990 }
def xinvC_130 : Interval := { lo := 58941472254798136252029524644440, hi := 58941472254798136252029724644441 }
theorem p1C_ok_130 : checkIntervalSub p1C_130 (psiAtOneInt ⟨130, by decide⟩) = true := by decide +kernel
theorem d1C_ok_130 : checkIntervalSub d1C_130 (psiDerivAtOneInt ⟨130, by decide⟩) = true := by decide +kernel
theorem d50C_ok_130 : checkIntervalSub d50C_130 (psiDerivAt1_50Int ⟨130, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_130 : checkIntervalSub gm3C_130 (gMin3Int ⟨130, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_130 : checkIntervalSub xinvC_130 (xInvSqrtTwoPiList.getD 130 (ofInt 0)) = true := by decide +kernel

def p1C_131 : Interval := { lo := 45335894147321080414182356655451, hi := 45335894147321080414182556655452 }
def d1C_131 : Interval := { lo := 47917200828352831513497310766667, hi := 47917200828352831513497510766668 }
def d50C_131 : Interval := { lo := 6324003238707511555075291570, hi := 6324003238707511555275291571 }
def gm3C_131 : Interval := { lo := -33665116817642951303324755334256, hi := -33665116817642951303324555334255 }
def xinvC_131 : Interval := { lo := 59841342060214901690991808990157, hi := 59841342060214901690992008990158 }
theorem p1C_ok_131 : checkIntervalSub p1C_131 (psiAtOneInt ⟨131, by decide⟩) = true := by decide +kernel
theorem d1C_ok_131 : checkIntervalSub d1C_131 (psiDerivAtOneInt ⟨131, by decide⟩) = true := by decide +kernel
theorem d50C_ok_131 : checkIntervalSub d50C_131 (psiDerivAt1_50Int ⟨131, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_131 : checkIntervalSub gm3C_131 (gMin3Int ⟨131, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_131 : checkIntervalSub xinvC_131 (xInvSqrtTwoPiList.getD 131 (ofInt 0)) = true := by decide +kernel

def p1C_132 : Interval := { lo := 46803914944753123653205832874561, hi := 46803914944753123653206032874562 }
def d1C_132 : Interval := { lo := 48972527021972090713214855733231, hi := 48972527021972090713215055733232 }
def d50C_132 : Interval := { lo := 8945587953833517858683363685, hi := 8945587953833517858883363686 }
def gm3C_132 : Interval := { lo := -35211956451287062903645100177987, hi := -35211956451287062903644900177986 }
def xinvC_132 : Interval := { lo := 60754950335943373472533670196113, hi := 60754950335943373472533870196114 }
theorem p1C_ok_132 : checkIntervalSub p1C_132 (psiAtOneInt ⟨132, by decide⟩) = true := by decide +kernel
theorem d1C_ok_132 : checkIntervalSub d1C_132 (psiDerivAtOneInt ⟨132, by decide⟩) = true := by decide +kernel
theorem d50C_ok_132 : checkIntervalSub d50C_132 (psiDerivAt1_50Int ⟨132, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_132 : checkIntervalSub gm3C_132 (gMin3Int ⟨132, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_132 : checkIntervalSub xinvC_132 (xInvSqrtTwoPiList.getD 132 (ofInt 0)) = true := by decide +kernel

def p1C_133 : Interval := { lo := 48304291643838762149665730898232, hi := 48304291643838762149665930898233 }
def d1C_133 : Interval := { lo := 50041310364945981256832814289126, hi := 50041310364945981256833014289127 }
def d50C_133 : Interval := { lo := 12529764239169342952505554138, hi := 12529764239169342952705554139 }
def gm3C_133 : Interval := { lo := -36735180739634841360302229694213, hi := -36735180739634841360302029694212 }
def xinvC_133 : Interval := { lo := 61682614123606129435330021574469, hi := 61682614123606129435330221574470 }
theorem p1C_ok_133 : checkIntervalSub p1C_133 (psiAtOneInt ⟨133, by decide⟩) = true := by decide +kernel
theorem d1C_ok_133 : checkIntervalSub d1C_133 (psiDerivAtOneInt ⟨133, by decide⟩) = true := by decide +kernel
theorem d50C_ok_133 : checkIntervalSub d50C_133 (psiDerivAt1_50Int ⟨133, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_133 : checkIntervalSub gm3C_133 (gMin3Int ⟨133, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_133 : checkIntervalSub xinvC_133 (xInvSqrtTwoPiList.getD 133 (ofInt 0)) = true := by decide +kernel

def p1C_134 : Interval := { lo := 49837620067284507107760943409340, hi := 49837620067284507107761143409341 }
def d1C_134 : Interval := { lo := 51123845985112967920636207664230, hi := 51123845985112967920636407664231 }
def d50C_134 : Interval := { lo := 17383496041446339046574340971, hi := 17383496041446339046774340972 }
def gm3C_134 : Interval := { lo := -38234592696690015552449497229257, hi := -38234592696690015552449297229256 }
def xinvC_134 : Interval := { lo := 62624660295573734327782130338536, hi := 62624660295573734327782330338537 }
theorem p1C_ok_134 : checkIntervalSub p1C_134 (psiAtOneInt ⟨134, by decide⟩) = true := by decide +kernel
theorem d1C_ok_134 : checkIntervalSub d1C_134 (psiDerivAtOneInt ⟨134, by decide⟩) = true := by decide +kernel
theorem d50C_ok_134 : checkIntervalSub d50C_134 (psiDerivAt1_50Int ⟨134, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_134 : checkIntervalSub gm3C_134 (gMin3Int ⟨134, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_134 : checkIntervalSub xinvC_134 (xInvSqrtTwoPiList.getD 134 (ofInt 0)) = true := by decide +kernel

def p1C_135 : Interval := { lo := 51404516941142609107750345719819, hi := 51404516941142609107750545719820 }
def d1C_135 : Interval := { lo := 52220441419588129085731860178689, hi := 52220441419588129085732060178690 }
def d50C_135 : Interval := { lo := 23896209416224594087736381197, hi := 23896209416224594087936381198 }
def gm3C_135 : Interval := { lo := -39710038595028699746250643135071, hi := -39710038595028699746250443135070 }
def xinvC_135 : Interval := { lo := 63581425938978333046678803302042, hi := 63581425938978333046679003302043 }
theorem p1C_ok_135 : checkIntervalSub p1C_135 (psiAtOneInt ⟨135, by decide⟩) = true := by decide +kernel
theorem d1C_ok_135 : checkIntervalSub d1C_135 (psiDerivAtOneInt ⟨135, by decide⟩) = true := by decide +kernel
theorem d50C_ok_135 : checkIntervalSub d50C_135 (psiDerivAt1_50Int ⟨135, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_135 : checkIntervalSub gm3C_135 (gMin3Int ⟨135, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_135 : checkIntervalSub xinvC_135 (xInvSqrtTwoPiList.getD 135 (ofInt 0)) = true := by decide +kernel

def p1C_136 : Interval := { lo := 53005620724975211914676646736061, hi := 53005620724975211914676846736062 }
def d1C_136 : Interval := { lo := 53331416908261020219010628579076, hi := 53331416908261020219010828579077 }
def d50C_136 : Interval := { lo := 32557475892551142898251644916, hi := 32557475892551142898451644917 }
def gm3C_136 : Interval := { lo := -41161405055935080173929628776734, hi := -41161405055935080173929428776733 }
def xinvC_136 : Interval := { lo := 64553258757869618359573849068122, hi := 64553258757869618359574049068123 }
theorem p1C_ok_136 : checkIntervalSub p1C_136 (psiAtOneInt ⟨136, by decide⟩) = true := by decide +kernel
theorem d1C_ok_136 : checkIntervalSub d1C_136 (psiDerivAtOneInt ⟨136, by decide⟩) = true := by decide +kernel
theorem d50C_ok_136 : checkIntervalSub d50C_136 (psiDerivAt1_50Int ⟨136, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_136 : checkIntervalSub gm3C_136 (gMin3Int ⟨136, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_136 : checkIntervalSub xinvC_136 (xInvSqrtTwoPiList.getD 136 (ofInt 0)) = true := by decide +kernel

def p1C_137 : Interval := { lo := 54641592477710949437674882430756, hi := 54641592477710949437675082430757 }
def d1C_137 : Interval := { lo := 54457105711114081522251395995744, hi := 54457105711114081522251595995745 }
def d50C_137 : Interval := { lo := 43977379366231195386615391764, hi := 43977379366231195386815391765 }
def gm3C_137 : Interval := { lo := -42588616283865571816947704481604, hi := -42588616283865571816947504481603 }
def xinvC_137 : Interval := { lo := 65540517494521082804419609846362, hi := 65540517494521082804419809846363 }
theorem p1C_ok_137 : checkIntervalSub p1C_137 (psiAtOneInt ⟨137, by decide⟩) = true := by decide +kernel
theorem d1C_ok_137 : checkIntervalSub d1C_137 (psiDerivAtOneInt ⟨137, by decide⟩) = true := by decide +kernel
theorem d50C_ok_137 : checkIntervalSub d50C_137 (psiDerivAt1_50Int ⟨137, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_137 : checkIntervalSub gm3C_137 (gMin3Int ⟨137, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_137 : checkIntervalSub xinvC_137 (xInvSqrtTwoPiList.getD 137 (ofInt 0)) = true := by decide +kernel

def p1C_138 : Interval := { lo := 56313116761512195618668353670650, hi := 56313116761512195618668553670651 }
def d1C_138 : Interval := { lo := 55597854450281401179300518451196, hi := 55597854450281401179300718451197 }
def d50C_138 : Interval := { lo := 58909742051122318068818537993, hi := 58909742051122318069018537994 }
def gm3C_138 : Interval := { lo := -43991631440931184495306622635933, hi := -43991631440931184495306422635932 }
def xinvC_138 : Interval := { lo := 66543572370958970680382902797054, hi := 66543572370958970680383102797055 }
theorem p1C_ok_138 : checkIntervalSub p1C_138 (psiAtOneInt ⟨138, by decide⟩) = true := by decide +kernel
theorem d1C_ok_138 : checkIntervalSub d1C_138 (psiDerivAtOneInt ⟨138, by decide⟩) = true := by decide +kernel
theorem d50C_ok_138 : checkIntervalSub d50C_138 (psiDerivAt1_50Int ⟨138, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_138 : checkIntervalSub gm3C_138 (gMin3Int ⟨138, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_138 : checkIntervalSub xinvC_138 (xInvSqrtTwoPiList.getD 138 (ofInt 0)) = true := by decide +kernel

def p1C_139 : Interval := { lo := 58020902586099575484070598558938, hi := 58020902586099575484070798558939 }
def d1C_139 : Interval := { lo := 56754023477836396829999154588344, hi := 56754023477836396829999354588345 }
def d50C_139 : Interval := { lo := 78278353717075931424888305228, hi := 78278353717075931425088305229 }
def gm3C_139 : Interval := { lo := -45370442156889221239972566276878, hi := -45370442156889221239972366276877 }
def xinvC_139 : Interval := { lo := 67562805551855534167248829505016, hi := 67562805551855534167249029505017 }
theorem p1C_ok_139 : checkIntervalSub p1C_139 (psiAtOneInt ⟨139, by decide⟩) = true := by decide +kernel
theorem d1C_ok_139 : checkIntervalSub d1C_139 (psiDerivAtOneInt ⟨139, by decide⟩) = true := by decide +kernel
theorem d50C_ok_139 : checkIntervalSub d50C_139 (psiDerivAt1_50Int ⟨139, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_139 : checkIntervalSub gm3C_139 (gMin3Int ⟨139, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_139 : checkIntervalSub xinvC_139 (xInvSqrtTwoPiList.getD 139 (ofInt 0)) = true := by decide +kernel

def p1C_140 : Interval := { lo := 59765684396119354633703785338427, hi := 59765684396119354633703985338428 }
def d1C_140 : Interval := { lo := 57925987270371612314136416073515, hi := 57925987270371612314136616073516 }
def d50C_140 : Interval := { lo := 103206309372958175954301657380, hi := 103206309372958175954501657381 }
def gm3C_140 : Interval := { lo := -46725070169993486620294314615091, hi := -46725070169993486620294114615090 }
def xinvC_140 : Interval := { lo := 68598611630002448279917454208229, hi := 68598611630002448279917654208230 }
theorem p1C_ok_140 : checkIntervalSub p1C_140 (psiAtOneInt ⟨140, by decide⟩) = true := by decide +kernel
theorem d1C_ok_140 : checkIntervalSub d1C_140 (psiDerivAtOneInt ⟨140, by decide⟩) = true := by decide +kernel
theorem d50C_ok_140 : checkIntervalSub d50C_140 (psiDerivAt1_50Int ⟨140, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_140 : checkIntervalSub gm3C_140 (gMin3Int ⟨140, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_140 : checkIntervalSub xinvC_140 (xInvSqrtTwoPiList.getD 140 (ofInt 0)) = true := by decide +kernel

def p1C_141 : Interval := { lo := 61548223104289760238913660879345, hi := 61548223104289760238913860879346 }
def d1C_141 : Interval := { lo := 59114134851514640617380861932275, hi := 59114134851514640617381061932276 }
def d50C_141 : Interval := { lo := 135048514086467557408172526588, hi := 135048514086467557408372526589 }
def gm3C_141 : Interval := { lo := -48055565093959346704573741224271, hi := -48055565093959346704573541224270 }
def xinvC_141 : Interval := { lo := 69651398135659967541974089152478, hi := 69651398135659967541974289152479 }
theorem p1C_ok_141 : checkIntervalSub p1C_141 (psiAtOneInt ⟨141, by decide⟩) = true := by decide +kernel
theorem d1C_ok_141 : checkIntervalSub d1C_141 (psiDerivAtOneInt ⟨141, by decide⟩) = true := by decide +kernel
theorem d50C_ok_141 : checkIntervalSub d50C_141 (psiDerivAt1_50Int ⟨141, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_141 : checkIntervalSub gm3C_141 (gMin3Int ⟨141, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_141 : checkIntervalSub xinvC_141 (xInvSqrtTwoPiList.getD 141 (ofInt 0)) = true := by decide +kernel

def p1C_142 : Interval := { lo := 63369307173225039745886565791440, hi := 63369307173225039745886765791441 }
def d1C_142 : Interval := { lo := 60318870243611524525741826829778, hi := 60318870243611524525742026829779 }
def d50C_142 : Interval := { lo := 175427360435639003861733373640, hi := 175427360435639003861933373641 }
def gm3C_142 : Interval := { lo := -49362002306249503287166178122217, hi := -49362002306249503287165978122216 }
def xinvC_142 : Interval := { lo := 70721586071163065634808519715640, hi := 70721586071163065634808719715641 }
theorem p1C_ok_142 : checkIntervalSub p1C_142 (psiAtOneInt ⟨142, by decide⟩) = true := by decide +kernel
theorem d1C_ok_142 : checkIntervalSub d1C_142 (psiDerivAtOneInt ⟨142, by decide⟩) = true := by decide +kernel
theorem d50C_ok_142 : checkIntervalSub d50C_142 (psiDerivAt1_50Int ⟨142, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_142 : checkIntervalSub gm3C_142 (gMin3Int ⟨142, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_142 : checkIntervalSub xinvC_142 (xInvSqrtTwoPiList.getD 142 (ofInt 0)) = true := by decide +kernel

def p1C_143 : Interval := { lo := 65229753749012106723558029389963, hi := 65229753749012106723558229389964 }
def d1C_143 : Interval := { lo := 61540612949903254388228493356002, hi := 61540612949903254388228693356003 }
def d50C_143 : Interval := { lo := 226271525110750846026505445801, hi := 226271525110750846026705445802 }
def gm3C_143 : Interval := { lo := -50644480952872206157050036027088, hi := -50644480952872206157049836027087 }
def xinvC_143 : Interval := { lo := 71809610472257882029190190788188, hi := 71809610472257882029190390788189 }
theorem p1C_ok_143 : checkIntervalSub p1C_143 (psiAtOneInt ⟨143, by decide⟩) = true := by decide +kernel
theorem d1C_ok_143 : checkIntervalSub d1C_143 (psiDerivAtOneInt ⟨143, by decide⟩) = true := by decide +kernel
theorem d50C_ok_143 : checkIntervalSub d50C_143 (psiDerivAt1_50Int ⟨143, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_143 : checkIntervalSub gm3C_143 (gMin3Int ⟨143, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_143 : checkIntervalSub xinvC_143 (xInvSqrtTwoPiList.getD 143 (ofInt 0)) = true := by decide +kernel

def p1C_144 : Interval := { lo := 67130409849805020284477936371271, hi := 67130409849805020284478136371272 }
def d1C_144 : Interval := { lo := 62779798468622634646786170646934, hi := 62779798468622634646786370646935 }
def d50C_144 : Interval := { lo := 289857767642809828727829712216, hi := 289857767642809828728029712217 }
def gm3C_144 : Interval := { lo := -51903122064900478979041312988611, hi := -51903122064900478979041112988610 }
def xinvC_144 : Interval := { lo := 72915920997740846598267352130863, hi := 72915920997740846598267552130864 }
theorem p1C_ok_144 : checkIntervalSub p1C_144 (psiAtOneInt ⟨144, by decide⟩) = true := by decide +kernel
theorem d1C_ok_144 : checkIntervalSub d1C_144 (psiDerivAtOneInt ⟨144, by decide⟩) = true := by decide +kernel
theorem d50C_ok_144 : checkIntervalSub d50C_144 (psiDerivAt1_50Int ⟨144, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_144 : checkIntervalSub gm3C_144 (gMin3Int ⟨144, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_144 : checkIntervalSub xinvC_144 (xInvSqrtTwoPiList.getD 144 (ofInt 0)) = true := by decide +kernel

def p1C_145 : Interval := { lo := 69072153612908459195710149604947, hi := 69072153612908459195710349604948 }
def d1C_145 : Interval := { lo := 64036878840548344443534261459620, hi := 64036878840548344443534461459621 }
def d50C_145 : Interval := { lo := 368855547566865912721118609161, hi := 368855547566865912721318609162 }
def gm3C_145 : Interval := { lo := -53138066781964031204514390420816, hi := -53138066781964031204514190420815 }
def xinvC_145 : Interval := { lo := 74040982549079454634617007733584, hi := 74040982549079454634617207733585 }
theorem p1C_ok_145 : checkIntervalSub p1C_145 (psiAtOneInt ⟨145, by decide⟩) = true := by decide +kernel
theorem d1C_ok_145 : checkIntervalSub d1C_145 (psiDerivAtOneInt ⟨145, by decide⟩) = true := by decide +kernel
theorem d50C_ok_145 : checkIntervalSub d50C_145 (psiDerivAt1_50Int ⟨145, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_145 : checkIntervalSub gm3C_145 (gMin3Int ⟨145, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_145 : checkIntervalSub xinvC_145 (xInvSqrtTwoPiList.getD 145 (ofInt 0)) = true := by decide +kernel

def p1C_146 : Interval := { lo := 71055895604044058962701224860339, hi := 71055895604044058962701424860340 }
def d1C_146 : Interval := { lo := 65312323231671053837666028279543, hi := 65312323231671053837666228279544 }
def d50C_146 : Interval := { lo := 466374208159422002329290065351, hi := 466374208159422002329490065352 }
def gm3C_146 : Interval := { lo := -54349474678030670237197297092272, hi := -54349474678030670237197097092271 }
def xinvC_146 : Interval := { lo := 75185275921808466227143580526095, hi := 75185275921808466227143780526096 }
theorem p1C_ok_146 : checkIntervalSub p1C_146 (psiAtOneInt ⟨146, by decide⟩) = true := by decide +kernel
theorem d1C_ok_146 : checkIntervalSub d1C_146 (psiDerivAtOneInt ⟨146, by decide⟩) = true := by decide +kernel
theorem d50C_ok_146 : checkIntervalSub d50C_146 (psiDerivAt1_50Int ⟨146, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_146 : checkIntervalSub gm3C_146 (gMin3Int ⟨146, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_146 : checkIntervalSub xinvC_146 (xInvSqrtTwoPiList.getD 146 (ofInt 0)) = true := by decide +kernel

def p1C_147 : Interval := { lo := 73082580192734377037266732252159, hi := 73082580192734377037266932252160 }
def d1C_147 : Interval := { lo := 66606618552753626139168344858899, hi := 66606618552753626139168544858900 }
def d50C_147 : Interval := { lo := 586012406973753564434298994568, hi := 586012406973753564434498994569 }
def gm3C_147 : Interval := { lo := -55537522184877506565953815947005, hi := -55537522184877506565953615947004 }
def xinvC_147 : Interval := { lo := 76349298490619012502299921815028, hi := 76349298490619012502300121815029 }
theorem p1C_ok_147 : checkIntervalSub p1C_147 (psiAtOneInt ⟨147, by decide⟩) = true := by decide +kernel
theorem d1C_ok_147 : checkIntervalSub d1C_147 (psiDerivAtOneInt ⟨147, by decide⟩) = true := by decide +kernel
theorem d50C_ok_147 : checkIntervalSub d50C_147 (psiDerivAt1_50Int ⟨147, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_147 : checkIntervalSub gm3C_147 (gMin3Int ⟨147, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_147 : checkIntervalSub xinvC_147 (xInvSqrtTwoPiList.getD 147 (ofInt 0)) = true := by decide +kernel

def p1C_148 : Interval := { lo := 75153186997999870442602142823192, hi := 75153186997999870442602342823193 }
def d1C_148 : Interval := { lo := 67920270117704463355185237643161, hi := 67920270117704463355185437643162 }
def d50C_148 : Interval := { lo := 731909407560986028700330325068, hi := 731909407560986028700530325069 }
def gm3C_148 : Interval := { lo := -56702401108750793994609108381599, hi := -56702401108750793994608908381598 }
def xinvC_148 : Interval := { lo := 77533564930191481321372025561160, hi := 77533564930191481321372225561161 }
theorem p1C_ok_148 : checkIntervalSub p1C_148 (psiAtOneInt ⟨148, by decide⟩) = true := by decide +kernel
theorem d1C_ok_148 : checkIntervalSub d1C_148 (psiDerivAtOneInt ⟨148, by decide⟩) = true := by decide +kernel
theorem d50C_ok_148 : checkIntervalSub d50C_148 (psiDerivAt1_50Int ⟨148, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_148 : checkIntervalSub gm3C_148 (gMin3Int ⟨148, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_148 : checkIntervalSub xinvC_148 (xInvSqrtTwoPiList.getD 148 (ofInt 0)) = true := by decide +kernel

def p1C_149 : Interval := { lo := 77268732408846293775017213326750, hi := 77268732408846293775017413326751 }
def d1C_149 : Interval := { lo := 69253802342830741473535983262960, hi := 69253802342830741473536183262961 }
def d50C_149 : Interval := { lo := 908797784843494521912065892139, hi := 908797784843494521912265892140 }
def gm3C_149 : Interval := { lo := -57844317235823999187001337349263, hi := -57844317235823999187001137349262 }
def xinvC_149 : Interval := { lo := 78738607973966975909199780250206, hi := 78738607973966975909199980250207 }
theorem p1C_ok_149 : checkIntervalSub p1C_149 (psiAtOneInt ⟨149, by decide⟩) = true := by decide +kernel
theorem d1C_ok_149 : checkIntervalSub d1C_149 (psiDerivAtOneInt ⟨149, by decide⟩) = true := by decide +kernel
theorem d50C_ok_149 : checkIntervalSub d50C_149 (psiDerivAt1_50Int ⟨149, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_149 : checkIntervalSub gm3C_149 (gMin3Int ⟨149, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_149 : checkIntervalSub xinvC_149 (xInvSqrtTwoPiList.getD 149 (ofInt 0)) = true := by decide +kernel

def p1C_150 : Interval := { lo := 79430271184325201619520142128885, hi := 79430271184325201619520342128886 }
def d1C_150 : Interval := { lo := 70607759489197529241005433313044, hi := 70607759489197529241005633313045 }
def d50C_150 : Interval := { lo := 1122057040382589945777994244568, hi := 1122057040382589945778194244569 }
def gm3C_150 : Interval := { lo := -58963489022184137617232808852897, hi := -58963489022184137617232608852896 }
def xinvC_150 : Interval := { lo := 79964979213207523498582008473573, hi := 79964979213207523498582208473574 }
theorem p1C_ok_150 : checkIntervalSub p1C_150 (psiAtOneInt ⟨150, by decide⟩) = true := by decide +kernel
theorem d1C_ok_150 : checkIntervalSub d1C_150 (psiDerivAtOneInt ⟨150, by decide⟩) = true := by decide +kernel
theorem d50C_ok_150 : checkIntervalSub d50C_150 (psiDerivAt1_50Int ⟨150, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_150 : checkIntervalSub gm3C_150 (gMin3Int ⟨150, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_150 : checkIntervalSub xinvC_150 (xInvSqrtTwoPiList.getD 150 (ofInt 0)) = true := by decide +kernel

def p1C_151 : Interval := { lo := 81638898138280799204621672223179, hi := 81638898138280799204621872223180 }
def d1C_151 : Interval := { lo := 71982706450490578693075074730926, hi := 71982706450490578693075274730927 }
def d50C_151 : Interval := { lo := 1377767574923230583651868480118, hi := 1377767574923230583652068480119 }
def gm3C_151 : Interval := { lo := -60060146364204353736816022687047, hi := -60060146364204353736815822687046 }
def xinvC_151 : Interval := { lo := 81213249938863080866346062200927, hi := 81213249938863080866346262200928 }
theorem p1C_ok_151 : checkIntervalSub p1C_151 (psiAtOneInt ⟨151, by decide⟩) = true := by decide +kernel
theorem d1C_ok_151 : checkIntervalSub d1C_151 (psiDerivAtOneInt ⟨151, by decide⟩) = true := by decide +kernel
theorem d50C_ok_151 : checkIntervalSub d50C_151 (psiDerivAt1_50Int ⟨151, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_151 : checkIntervalSub gm3C_151 (gMin3Int ⟨151, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_151 : checkIntervalSub xinvC_151 (xInvSqrtTwoPiList.getD 151 (ofInt 0)) = true := by decide +kernel

def p1C_152 : Interval := { lo := 83895749914254463177211653258805, hi := 83895749914254463177211853258806 }
def d1C_152 : Interval := { lo := 73379229588966014270231875241417, hi := 73379229588966014270232075241418 }
def d50C_152 : Interval := { lo := 1682764425604775440566786492843, hi := 1682764425604775440566986492844 }
def gm3C_152 : Interval := { lo := -61134529445294253764506958756900, hi := -61134529445294253764506758756899 }
def xinvC_152 : Interval := { lo := 82484012028944864492988747526973, hi := 82484012028944864492988947526974 }
theorem p1C_ok_152 : checkIntervalSub p1C_152 (psiAtOneInt ⟨152, by decide⟩) = true := by decide +kernel
theorem d1C_ok_152 : checkIntervalSub d1C_152 (psiDerivAtOneInt ⟨152, by decide⟩) = true := by decide +kernel
theorem d50C_ok_152 : checkIntervalSub d50C_152 (psiDerivAt1_50Int ⟨152, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_152 : checkIntervalSub gm3C_152 (gMin3Int ⟨152, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_152 : checkIntervalSub xinvC_152 (xInvSqrtTwoPiList.getD 152 (ofInt 0)) = true := by decide +kernel

def p1C_153 : Interval := { lo := 86202006856406310682564444735027, hi := 86202006856406310682564644735028 }
def d1C_153 : Interval := { lo := 74797937622270442656884386938975, hi := 74797937622270442656884586938976 }
def d50C_153 : Interval := { lo := 2044690145381873177535338327080, hi := 2044690145381873177535538327081 }
def gm3C_153 : Interval := { lo := -62186887655156966126705184315238, hi := -62186887655156966126704984315237 }
def xinvC_153 : Interval := { lo := 83777878884300862367388572586220, hi := 83777878884300862367388772586221 }
theorem p1C_ok_153 : checkIntervalSub p1C_153 (psiAtOneInt ⟨153, by decide⟩) = true := by decide +kernel
theorem d1C_ok_153 : checkIntervalSub d1C_153 (psiDerivAtOneInt ⟨153, by decide⟩) = true := by decide +kernel
theorem d50C_ok_153 : checkIntervalSub d50C_153 (psiDerivAt1_50Int ⟨153, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_153 : checkIntervalSub gm3C_153 (gMin3Int ⟨153, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_153 : checkIntervalSub xinvC_153 (xInvSqrtTwoPiList.getD 153 (ofInt 0)) = true := by decide +kernel

def p1C_154 : Interval := { lo := 88558894982733939692048920468720, hi := 88558894982733939692049120468721 }
def d1C_154 : Interval := { lo := 76239462564131498620490734952702, hi := 76239462564131498620490934952703 }
def d50C_154 : Interval := { lo := 2472046183530401998536995531211, hi := 2472046183530401998537195531212 }
def gm3C_154 : Interval := { lo := -63217478577821879621055054458362, hi := -63217478577821879621054854458361 }
def xinvC_154 : Interval := { lo := 85095486415901924422970045811691, hi := 85095486415901924422970245811692 }
theorem p1C_ok_154 : checkIntervalSub p1C_154 (psiAtOneInt ⟨154, by decide⟩) = true := by decide +kernel
theorem d1C_ok_154 : checkIntervalSub d1C_154 (psiDerivAtOneInt ⟨154, by decide⟩) = true := by decide +kernel
theorem d50C_ok_154 : checkIntervalSub d50C_154 (psiDerivAt1_50Int ⟨154, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_154 : checkIntervalSub gm3C_154 (gMin3Int ⟨154, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_154 : checkIntervalSub xinvC_154 (xInvSqrtTwoPiList.getD 154 (ofInt 0)) = true := by decide +kernel

def p1C_155 : Interval := { lo := 90967688067324884930522261156249, hi := 90967688067324884930522461156250 }
def d1C_155 : Interval := { lo := 77704460722153016084748279586534, hi := 77704460722153016084748479586535 }
def d50C_155 : Interval := { lo := 2974242119360983614181787212784, hi := 2974242119360983614181987212785 }
def gm3C_155 : Interval := { lo := -64226567044863266277855411982915, hi := -64226567044863266277855211982914 }
def xinvC_155 : Interval := { lo := 86437494086977080220321546319116, hi := 86437494086977080220321746319117 }
theorem p1C_ok_155 : checkIntervalSub p1C_155 (psiAtOneInt ⟨155, by decide⟩) = true := by decide +kernel
theorem d1C_ok_155 : checkIntervalSub d1C_155 (psiDerivAtOneInt ⟨155, by decide⟩) = true := by decide +kernel
theorem d50C_ok_155 : checkIntervalSub d50C_155 (psiDerivAt1_50Int ⟨155, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_155 : checkIntervalSub gm3C_155 (gMin3Int ⟨155, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_155 : checkIntervalSub xinvC_155 (xInvSqrtTwoPiList.getD 155 (ofInt 0)) = true := by decide +kernel

def p1C_156 : Interval := { lo := 93429709838874729144257537857341, hi := 93429709838874729144257737857342 }
def d1C_156 : Interval := { lo := 79193613756202508477512698446181, hi := 79193613756202508477512898446182 }
def d50C_156 : Interval := { lo := 3561642106863311196857766836820, hi := 3561642106863311196857966836821 }
def gm3C_156 : Interval := { lo := -65214424250356486401054137596718, hi := -65214424250356486401053937596717 }
def xinvC_156 : Interval := { lo := 87804586013586351079305785153782, hi := 87804586013586351079305985153783 }
theorem p1C_ok_156 : checkIntervalSub p1C_156 (psiAtOneInt ⟨156, by decide⟩) = true := by decide +kernel
theorem d1C_ok_156 : checkIntervalSub d1C_156 (psiDerivAtOneInt ⟨156, by decide⟩) = true := by decide +kernel
theorem d50C_ok_156 : checkIntervalSub d50C_156 (psiDerivAt1_50Int ⟨156, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_156 : checkIntervalSub gm3C_156 (gMin3Int ⟨156, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_156 : checkIntervalSub xinvC_156 (xInvSqrtTwoPiList.getD 156 (ofInt 0)) = true := by decide +kernel

def p1C_157 : Interval := { lo := 95946336303240820220808625366801, hi := 95946336303240820220808825366802 }
def d1C_157 : Interval := { lo := 80707629801153272300114392321058, hi := 80707629801153272300114592321059 }
def d50C_157 : Interval := { lo := 4245607906082105981668954198416, hi := 4245607906082105981669154198417 }
def gm3C_157 : Interval := { lo := -66181326924264306981063370411866, hi := -66181326924264306981063170411865 }
def xinvC_157 : Interval := { lo := 89197472127490136482799160570234, hi := 89197472127490136482799360570235 }
theorem p1C_ok_157 : checkIntervalSub p1C_157 (psiAtOneInt ⟨157, by decide⟩) = true := by decide +kernel
theorem d1C_ok_157 : checkIntervalSub d1C_157 (psiDerivAtOneInt ⟨157, by decide⟩) = true := by decide +kernel
theorem d50C_ok_157 : checkIntervalSub d50C_157 (psiDerivAt1_50Int ⟨157, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_157 : checkIntervalSub gm3C_157 (gMin3Int ⟨157, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_157 : checkIntervalSub xinvC_157 (xInvSqrtTwoPiList.getD 157 (ofInt 0)) = true := by decide +kernel

def p1C_158 : Interval := { lo := 98518998198386195567362359715285, hi := 98518998198386195567362559715286 }
def d1C_158 : Interval := { lo := 82247244658041200677647773368482, hi := 82247244658041200677647973368483 }
def d50C_158 : Interval := { lo := 5038537907393997862140849977325, hi := 5038537907393997862141049977326 }
def gm3C_158 : Interval := { lo := -67127556561085290636793975975091, hi := -67127556561085290636793775975090 }
def xinvC_158 : Interval := { lo := 90616889405468279703501933613666, hi := 90616889405468279703502133613667 }
theorem p1C_ok_158 : checkIntervalSub p1C_158 (psiAtOneInt ⟨158, by decide⟩) = true := by decide +kernel
theorem d1C_ok_158 : checkIntervalSub d1C_158 (psiDerivAtOneInt ⟨158, by decide⟩) = true := by decide +kernel
theorem d50C_ok_158 : checkIntervalSub d50C_158 (psiDerivAt1_50Int ⟨158, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_158 : checkIntervalSub gm3C_158 (gMin3Int ⟨158, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_158 : checkIntervalSub xinvC_158 (xInvSqrtTwoPiList.getD 158 (ofInt 0)) = true := by decide +kernel

def p1C_159 : Interval := { lo := 101149183590704058427120454438778, hi := 101149183590704058427120654438779 }
def d1C_159 : Interval := { lo := 83813223058019532566500563556494, hi := 83813223058019532566500763556495 }
def d50C_159 : Interval := { lo := 5953901597031295412458728513771, hi := 5953901597031295412458928513772 }
def gm3C_159 : Interval := { lo := -68053398700733602455049974194204, hi := -68053398700733602455049774194203 }
def xinvC_159 : Interval := { lo := 92063603169561387216910529215626, hi := 92063603169561387216910729215627 }
theorem p1C_ok_159 : checkIntervalSub p1C_159 (psiAtOneInt ⟨159, by decide⟩) = true := by decide +kernel
theorem d1C_ok_159 : checkIntervalSub d1C_159 (psiDerivAtOneInt ⟨159, by decide⟩) = true := by decide +kernel
theorem d50C_ok_159 : checkIntervalSub d50C_159 (psiDerivAt1_50Int ⟨159, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_159 : checkIntervalSub gm3C_159 (gMin3Int ⟨159, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_159 : checkIntervalSub xinvC_159 (xInvSqrtTwoPiList.getD 159 (ofInt 0)) = true := by decide +kernel

def p1C_160 : Interval := { lo := 103838440622404915968751431052773, hi := 103838440622404915968751631052774 }
def d1C_160 : Interval := { lo := 85406360003845731546235904175642, hi := 85406360003845731546236104175643 }
def d50C_160 : Interval := { lo := 7006268965425965536916642029651, hi := 7006268965425965536916842029652 }
def gm3C_160 : Interval := { lo := -68959142258754416680531413162440, hi := -68959142258754416680531213162439 }
def xinvC_160 : Interval := { lo := 93538408463054360895628029586556, hi := 93538408463054360895628229586557 }
theorem p1C_ok_160 : checkIntervalSub p1C_160 (psiAtOneInt ⟨160, by decide⟩) = true := by decide +kernel
theorem d1C_ok_160 : checkIntervalSub d1C_160 (psiDerivAtOneInt ⟨160, by decide⟩) = true := by decide +kernel
theorem d50C_ok_160 : checkIntervalSub d50C_160 (psiDerivAt1_50Int ⟨160, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_160 : checkIntervalSub gm3C_160 (gMin3Int ⟨160, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_160 : checkIntervalSub xinvC_160 (xInvSqrtTwoPiList.getD 160 (ofInt 0)) = true := by decide +kernel

def p1C_161 : Interval := { lo := 106588380420401738856327549928461, hi := 106588380420401738856327749928462 }
def d1C_161 : Interval := { lo := 87027482194016216810440007507384, hi := 87027482194016216810440207507385 }
def d50C_161 : Interval := { lo := 8211334423222600216846904031359, hi := 8211334423222600216847104031360 }
def gm3C_161 : Interval := { lo := -69845078903110959188575120669968, hi := -69845078903110959188574920669967 }
def xinvC_161 : Interval := { lo := 95042131507400137979810578984367, hi := 95042131507400137979810778984368 }
theorem p1C_ok_161 : checkIntervalSub p1C_161 (psiAtOneInt ⟨161, by decide⟩) = true := by decide +kernel
theorem d1C_ok_161 : checkIntervalSub d1C_161 (psiDerivAtOneInt ⟨161, by decide⟩) = true := by decide +kernel
theorem d50C_ok_161 : checkIntervalSub d50C_161 (psiDerivAt1_50Int ⟨161, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_161 : checkIntervalSub gm3C_161 (gMin3Int ⟨161, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_161 : checkIntervalSub xinvC_161 (xInvSqrtTwoPiList.getD 161 (ofInt 0)) = true := by decide +kernel

def p1C_162 : Interval := { lo := 109400680177949296055438079657188, hi := 109400680177949296055438279657189 }
def d1C_162 : Interval := { lo := 88677449535079788539904000579336, hi := 88677449535079788539904200579337 }
def d50C_162 : Interval := { lo := 9585934861920986945009477364822, hi := 9585934861920986945009677364823 }
def gm3C_162 : Interval := { lo := -70711502474907753116544871865688, hi := -70711502474907753116544671865687 }
def xinvC_162 : Interval := { lo := 96575631245693356194372980845501, hi := 96575631245693356194373180845502 }
theorem p1C_ok_162 : checkIntervalSub p1C_162 (psiAtOneInt ⟨162, by decide⟩) = true := by decide +kernel
theorem d1C_ok_162 : checkIntervalSub d1C_162 (psiDerivAtOneInt ⟨162, by decide⟩) = true := by decide +kernel
theorem d50C_ok_162 : checkIntervalSub d50C_162 (psiDerivAt1_50Int ⟨162, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_162 : checkIntervalSub gm3C_162 (gMin3Int ⟨162, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_162 : checkIntervalSub xinvC_162 (xInvSqrtTwoPiList.getD 162 (ofInt 0)) = true := by decide +kernel

def p1C_163 : Interval := { lo := 112277086421188884461734459073733, hi := 112277086421188884461734659073734 }
def d1C_163 : Interval := { lo := 90357156748112665682701528767216, hi := 90357156748112665682701728767217 }
def d50C_163 : Interval := { lo := 11148061575676805989577993099214, hi := 11148061575676805989578193099215 }
def gm3C_163 : Interval := { lo := -71558708450539574496551545655836, hi := -71558708450539574496551345655835 }
def xinvC_163 : Interval := { lo := 98139800978752438773226630743857, hi := 98139800978752438773226830743858 }
theorem p1C_ok_163 : checkIntervalSub p1C_163 (psiAtOneInt ⟨163, by decide⟩) = true := by decide +kernel
theorem d1C_ok_163 : checkIntervalSub d1C_163 (psiDerivAtOneInt ⟨163, by decide⟩) = true := by decide +kernel
theorem d50C_ok_163 : checkIntervalSub d50C_163 (psiDerivAt1_50Int ⟨163, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_163 : checkIntervalSub gm3C_163 (gMin3Int ⟨163, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_163 : checkIntervalSub xinvC_163 (xInvSqrtTwoPiList.getD 163 (ofInt 0)) = true := by decide +kernel

def p1C_164 : Interval := { lo := 115219418473726487219440846667328, hi := 115219418473726487219441046667329 }
def d1C_164 : Interval := { lo := 92067535075830826936032305731465, hi := 92067535075830826936032505731466 }
def d50C_164 : Interval := { lo := 12916865846307533660667988316615, hi := 12916865846307533660668188316616 }
def gm3C_164 : Interval := { lo := -72386993442876765853140024755715, hi := -72386993442876765853139824755714 }
def xinvC_164 : Interval := { lo := 99735570100358169484986414983595, hi := 99735570100358169484986614983596 }
theorem p1C_ok_164 : checkIntervalSub p1C_164 (psiAtOneInt ⟨164, by decide⟩) = true := by decide +kernel
theorem d1C_ok_164 : checkIntervalSub d1C_164 (psiDerivAtOneInt ⟨164, by decide⟩) = true := by decide +kernel
theorem d50C_ok_164 : checkIntervalSub d50C_164 (psiDerivAt1_50Int ⟨164, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_164 : checkIntervalSub gm3C_164 (gMin3Int ⟨164, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_164 : checkIntervalSub xinvC_164 (xInvSqrtTwoPiList.getD 164 (ofInt 0)) = true := by decide +kernel

def p1C_165 : Interval := { lo := 118229572133439274708740847152855, hi := 118229572133439274708741047152856 }
def d1C_165 : Interval := { lo := 93809554097352977048844266332741, hi := 93809554097352977048844466332742 }
def d50C_165 : Interval := { lo := 14912658083434125097037828115636, hi := 14912658083434125097038028115637 }
def gm3C_165 : Interval := { lo := -73196654739214746833294726626349, hi := -73196654739214746833294526626348 }
def xinvC_165 : Interval := { lo := 101363905938731364088822929513939, hi := 101363905938731364088823129513940 }
theorem p1C_ok_165 : checkIntervalSub p1C_165 (psiAtOneInt ⟨165, by decide⟩) = true := by decide +kernel
theorem d1C_ok_165 : checkIntervalSub d1C_165 (psiDerivAtOneInt ⟨165, by decide⟩) = true := by decide +kernel
theorem d50C_ok_165 : checkIntervalSub d50C_165 (psiDerivAt1_50Int ⟨165, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_165 : checkIntervalSub gm3C_165 (gMin3Int ⟨165, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_165 : checkIntervalSub xinvC_165 (xInvSqrtTwoPiList.getD 165 (ofInt 0)) = true := by decide +kernel

def p1C_166 : Interval := { lo := 121309523576871570145671083255371, hi := 121309523576871570145671283255372 }
def d1C_166 : Interval := { lo := 95584223658214584894252551914834, hi := 95584223658214584894252751914835 }
def d50C_166 : Interval := { lo := 17156900504316080422159410082292, hi := 17156900504316080422159610082293 }
def gm3C_166 : Interval := { lo := -73987989873828697607823062351618, hi := -73987989873828697607822862351617 }
def xinvC_166 : Interval := { lo := 103025815711916377138099372178930, hi := 103025815711916377138099572178931 }
theorem p1C_ok_166 : checkIntervalSub p1C_166 (psiAtOneInt ⟨166, by decide⟩) = true := by decide +kernel
theorem d1C_ok_166 : checkIntervalSub d1C_166 (psiDerivAtOneInt ⟨166, by decide⟩) = true := by decide +kernel
theorem d50C_ok_166 : checkIntervalSub d50C_166 (psiDerivAt1_50Int ⟨166, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_166 : checkIntervalSub gm3C_166 (gMin3Int ⟨166, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_166 : checkIntervalSub xinvC_166 (xInvSqrtTwoPiList.getD 166 (ofInt 0)) = true := by decide +kernel

def p1C_167 : Interval := { lo := 124461333507857262231981238470506, hi := 124461333507857262231981438470507 }
def d1C_167 : Interval := { lo := 97392595923875223286293100016146, hi := 97392595923875223286293300016147 }
def d50C_167 : Interval := { lo := 19672193431693984269211621494818, hi := 19672193431693984269211821494819 }
def gm3C_167 : Interval := { lo := -74761296233083409265125735920862, hi := -74761296233083409265125535920861 }
def xinvC_167 : Interval := { lo := 104722348605376077959235740732775, hi := 104722348605376077959235940732776 }
theorem p1C_ok_167 : checkIntervalSub p1C_167 (psiAtOneInt ⟨167, by decide⟩) = true := by decide +kernel
theorem d1C_ok_167 : checkIntervalSub d1C_167 (psiDerivAtOneInt ⟨167, by decide⟩) = true := by decide +kernel
theorem d50C_ok_167 : checkIntervalSub d50C_167 (psiDerivAt1_50Int ⟨167, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_167 : checkIntervalSub gm3C_167 (gMin3Int ⟨167, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_167 : checkIntervalSub xinvC_167 (xInvSqrtTwoPiList.getD 167 (ofInt 0)) = true := by decide +kernel

def p1C_168 : Interval := { lo := 127687151568402681802706631721300, hi := 127687151568402681802706831721301 }
def d1C_168 : Interval := { lo := 99235767565663648161089389244427, hi := 99235767565663648161089589244428 }
def d50C_168 : Interval := { lo := 22482255381273023179929639048109, hi := 22482255381273023179929839048110 }
def gm3C_168 : Interval := { lo := -75516870691153166765730747274352, hi := -75516870691153166765730547274351 }
def xinvC_168 : Interval := { lo := 106454597980803351429238138098279, hi := 106454597980803351429238338098280 }
theorem p1C_ok_168 : checkIntervalSub p1C_168 (psiAtOneInt ⟨168, by decide⟩) = true := by decide +kernel
theorem d1C_ok_168 : checkIntervalSub d1C_168 (psiDerivAtOneInt ⟨168, by decide⟩) = true := by decide +kernel
theorem d50C_ok_168 : checkIntervalSub d50C_168 (psiDerivAt1_50Int ⟨168, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_168 : checkIntervalSub gm3C_168 (gMin3Int ⟨168, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_168 : checkIntervalSub xinvC_168 (xInvSqrtTwoPiList.getD 168 (ofInt 0)) = true := by decide +kernel

def p1C_169 : Interval := { lo := 130989221031395038959939079002174, hi := 130989221031395038959939279002175 }
def d1C_169 : Interval := { lo := 101114882088874126453119518906688, hi := 101114882088874126453119718906689 }
def d50C_169 : Interval := { lo := 25611897201880819623359174157745, hi := 25611897201880819623359374157746 }
def gm3C_169 : Interval := { lo := -76255009274507254940641162225363, hi := -76255009274507254940640962225362 }
def xinvC_169 : Interval := { lo := 108223703725920566887963990726880, hi := 108223703725920566887964190726881 }
theorem p1C_ok_169 : checkIntervalSub p1C_169 (psiAtOneInt ⟨169, by decide⟩) = true := by decide +kernel
theorem d1C_ok_169 : checkIntervalSub d1C_169 (psiDerivAtOneInt ⟨169, by decide⟩) = true := by decide +kernel
theorem d50C_ok_169 : checkIntervalSub d50C_169 (psiDerivAt1_50Int ⟨169, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_169 : checkIntervalSub gm3C_169 (gMin3Int ⟨169, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_169 : checkIntervalSub xinvC_169 (xInvSqrtTwoPiList.getD 169 (ofInt 0)) = true := by decide +kernel

def p1C_170 : Interval := { lo := 134369883796381036357747465090933, hi := 134369883796381036357747665090934 }
def d1C_170 : Interval := { lo := 103031132313570659708290450173270, hi := 103031132313570659708290650173271 }
def d50C_170 : Interval := { lo := 29086990619446632190638620103743, hi := 29086990619446632190638820103744 }
def gm3C_170 : Interval := { lo := -76976006853413282288330832788346, hi := -76976006853413282288330632788345 }
def xinvC_170 : Interval := { lo := 110030854755879012786662442336740, hi := 110030854755879012786662642336741 }
theorem p1C_ok_170 : checkIntervalSub p1C_170 (psiAtOneInt ⟨170, by decide⟩) = true := by decide +kernel
theorem d1C_ok_170 : checkIntervalSub d1C_170 (psiDerivAtOneInt ⟨170, by decide⟩) = true := by decide +kernel
theorem d50C_ok_170 : checkIntervalSub d50C_170 (psiDerivAt1_50Int ⟨170, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_170 : checkIntervalSub gm3C_170 (gMin3Int ⟨170, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_170 : checkIntervalSub xinvC_170 (xInvSqrtTwoPiList.getD 170 (ofInt 0)) = true := by decide +kernel

def p1C_171 : Interval := { lo := 137831585711504349975112366950189, hi := 137831585711504349975112566950190 }
def d1C_171 : Interval := { lo := 104985763019581017389882650712138, hi := 104985763019581017389882850712139 }
def d50C_171 : Interval := { lo := 32934431619552882835392447267306, hi := 32934431619552882835392647267307 }
def gm3C_171 : Interval := { lo := -77680156858803047816673555682172, hi := -77680156858803047816673355682171 }
def xinvC_171 : Interval := { lo := 111877291677793077074463034198989, hi := 111877291677793077074463234198990 }
theorem p1C_ok_171 : checkIntervalSub p1C_171 (psiAtOneInt ⟨171, by decide⟩) = true := by decide +kernel
theorem d1C_ok_171 : checkIntervalSub d1C_171 (psiDerivAtOneInt ⟨171, by decide⟩) = true := by decide +kernel
theorem d50C_ok_171 : checkIntervalSub d50C_171 (psiDerivAt1_50Int ⟨171, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_171 : checkIntervalSub gm3C_171 (gMin3Int ⟨171, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_171 : checkIntervalSub xinvC_171 (xInvSqrtTwoPiList.getD 171 (ofInt 0)) = true := by decide +kernel

def p1C_172 : Interval := { lo := 141376882246717367041463517401875, hi := 141376882246717367041463717401876 }
def d1C_172 : Interval := { lo := 106980073768178927897757394218991, hi := 106980073768178927897757594218992 }
def d50C_172 : Interval := { lo := 37182099181344829564647822501556, hi := 37182099181344829564648022501557 }
def gm3C_172 : Interval := { lo := -78367751022934197293278793608184, hi := -78367751022934197293278593608183 }
def xinvC_172 : Interval := { lo := 113764309630957999918039463245024, hi := 113764309630957999918039663245025 }
theorem p1C_ok_172 : checkIntervalSub p1C_172 (psiAtOneInt ⟨172, by decide⟩) = true := by decide +kernel
theorem d1C_ok_172 : checkIntervalSub d1C_172 (psiDerivAtOneInt ⟨172, by decide⟩) = true := by decide +kernel
theorem d50C_ok_172 : checkIntervalSub d50C_172 (psiDerivAt1_50Int ⟨172, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_172 : checkIntervalSub gm3C_172 (gMin3Int ⟨172, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_172 : checkIntervalSub xinvC_172 (xInvSqrtTwoPiList.getD 172 (ofInt 0)) = true := by decide +kernel

def p1C_173 : Interval := { lo := 145008444545612167068360306327937, hi := 145008444545612167068360506327938 }
def d1C_173 : Interval := { lo := 109015421914070519107599532530297, hi := 109015421914070519107599732530298 }
def d50C_173 : Interval := { lo := 41858809947171289267556871386402, hi := 41858809947171289267557071386403 }
def gm3C_173 : Interval := { lo := -79039079142365505864804309988298, hi := -79039079142365505864804109988297 }
def xinvC_173 : Interval := { lo := 115693261316415476602584257380970, hi := 115693261316415476602584457380971 }
theorem p1C_ok_173 : checkIntervalSub p1C_173 (psiAtOneInt ⟨173, by decide⟩) = true := by decide +kernel
theorem d1C_ok_173 : checkIntervalSub d1C_173 (psiDerivAtOneInt ⟨173, by decide⟩) = true := by decide +kernel
theorem d50C_ok_173 : checkIntervalSub d50C_173 (psiDerivAt1_50Int ⟨173, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_173 : checkIntervalSub gm3C_173 (gMin3Int ⟨173, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_173 : checkIntervalSub xinvC_173 (xInvSqrtTwoPiList.getD 173 (ofInt 0)) = true := by decide +kernel

def p1C_174 : Interval := { lo := 148729065885671008443415623362246, hi := 148729065885671008443415823362247 }
def d1C_174 : Interval := { lo := 111093225822531549809163622409201, hi := 111093225822531549809163822409202 }
def d50C_174 : Interval := { lo := 46994269476781221531243884022621, hi := 46994269476781221531244084022622 }
def gm3C_174 : Interval := { lo := -79694428861844374676528829835978, hi := -79694428861844374676528629835977 }
def xinvC_174 : Interval := { lo := 117665560230759638156444664868286, hi := 117665560230759638156444864868287 }
theorem p1C_ok_174 : checkIntervalSub p1C_174 (psiAtOneInt ⟨174, by decide⟩) = true := by decide +kernel
theorem d1C_ok_174 : checkIntervalSub d1C_174 (psiDerivAtOneInt ⟨174, by decide⟩) = true := by decide +kernel
theorem d50C_ok_174 : checkIntervalSub d50C_174 (psiDerivAt1_50Int ⟨174, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_174 : checkIntervalSub gm3C_174 (gMin3Int ⟨174, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_174 : checkIntervalSub xinvC_174 (xInvSqrtTwoPiList.getD 174 (ofInt 0)) = true := by decide +kernel

def p1C_175 : Interval := { lo := 152541668579443170756194658195595, hi := 152541668579443170756194858195596 }
def d1C_175 : Interval := { lo := 113214968307897949205376507304755, hi := 113214968307897949205376707304756 }
def d50C_175 : Interval := { lo := 52619020791727299740220568686817, hi := 52619020791727299740220768686818 }
def gm3C_175 : Interval := { lo := -80334085477782139836969627064527, hi := -80334085477782139836969427064526 }
def xinvC_175 : Interval := { lo := 119682684120429803381983717980314, hi := 119682684120429803381983917980315 }
theorem p1C_ok_175 : checkIntervalSub p1C_175 (psiAtOneInt ⟨175, by decide⟩) = true := by decide +kernel
theorem d1C_ok_175 : checkIntervalSub d1C_175 (psiDerivAtOneInt ⟨175, by decide⟩) = true := by decide +kernel
theorem d50C_ok_175 : checkIntervalSub d50C_175 (psiDerivAt1_50Int ⟨175, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_175 : checkIntervalSub gm3C_175 (gMin3Int ⟨175, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_175 : checkIntervalSub xinvC_175 (xInvSqrtTwoPiList.getD 175 (ofInt 0)) = true := by decide +kernel

def p1C_176 : Interval := { lo := 156449311352141774567204449339900, hi := 156449311352141774567204649339901 }
def d1C_176 : Interval := { lo := 115382200311108124825646648417252, hi := 115382200311108124825646848417253 }
def d50C_176 : Interval := { lo := 58764390964535914327968108187066, hi := 58764390964535914327968308187067 }
def gm3C_176 : Interval := { lo := -80958331760066170115614730089924, hi := -80958331760066170115614530089923 }
def xinvC_176 : Interval := { lo := 121746178674230317233397232083423, hi := 121746178674230317233397432083424 }
theorem p1C_ok_176 : checkIntervalSub p1C_176 (psiAtOneInt ⟨176, by decide⟩) = true := by decide +kernel
theorem d1C_ok_176 : checkIntervalSub d1C_176 (psiDerivAtOneInt ⟨176, by decide⟩) = true := by decide +kernel
theorem d50C_ok_176 : checkIntervalSub d50C_176 (psiDerivAt1_50Int ⟨176, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_176 : checkIntervalSub gm3C_176 (gMin3Int ⟨176, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_176 : checkIntervalSub xinvC_176 (xInvSqrtTwoPiList.getD 176 (ofInt 0)) = true := by decide +kernel

def p1C_177 : Interval := { lo := 160455197234453722200950036556019, hi := 160455197234453722200950236556020 }
def d1C_177 : Interval := { lo := 117596544835647697889043847146476, hi := 117596544835647697889044047146477 }
def d50C_177 : Interval := { lo := 65462436548095803677240909284054, hi := 65462436548095803677241109284055 }
def gm3C_177 : Interval := { lo := -81567447791027587954260921118613, hi := -81567447791027587954260721118612 }
def xinvC_177 : Interval := { lo := 123857661473468052337169200002883, hi := 123857661473468052337169400002884 }
theorem p1C_ok_177 : checkIntervalSub p1C_177 (psiAtOneInt ⟨177, by decide⟩) = true := by decide +kernel
theorem d1C_ok_177 : checkIntervalSub d1C_177 (psiDerivAtOneInt ⟨177, by decide⟩) = true := by decide +kernel
theorem d50C_ok_177 : checkIntervalSub d50C_177 (psiDerivAt1_50Int ⟨177, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_177 : checkIntervalSub gm3C_177 (gMin3Int ⟨177, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_177 : checkIntervalSub xinvC_177 (xInvSqrtTwoPiList.getD 177 (ofInt 0)) = true := by decide +kernel

def p1C_178 : Interval := { lo := 164562682013004957164577869435006, hi := 164562682013004957164578069435007 }
def d1C_178 : Interval := { lo := 119859701163074174993662343760375, hi := 119859701163074174993662543760376 }
def d50C_178 : Interval := { lo := 72745888673685199483239079793186, hi := 72745888673685199483239279793187 }
def gm3C_178 : Interval := { lo := -82161710820449903521713612034473, hi := -82161710820449903521713412034472 }
def xinvC_178 : Interval := { lo := 126018826220923145913971096579272, hi := 126018826220923145913971296579273 }
theorem p1C_ok_178 : checkIntervalSub p1C_178 (psiAtOneInt ⟨178, by decide⟩) = true := by decide +kernel
theorem d1C_ok_178 : checkIntervalSub d1C_178 (psiDerivAtOneInt ⟨178, by decide⟩) = true := by decide +kernel
theorem d50C_ok_178 : checkIntervalSub d50C_178 (psiDerivAt1_50Int ⟨178, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_178 : checkIntervalSub gm3C_178 (gMin3Int ⟨178, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_178 : checkIntervalSub xinvC_178 (xInvSqrtTwoPiList.getD 178 (ofInt 0)) = true := by decide +kernel

def p1C_179 : Interval := { lo := 168775283284963425247319483994667, hi := 168775283284963425247319683994668 }
def d1C_179 : Interval := { lo := 122173449371321370315058828957747, hi := 122173449371321370315059028957748 }
def d50C_179 : Interval := { lo := 80648098671368896738057443340299, hi := 80648098671368896738057643340300 }
def gm3C_179 : Interval := { lo := -82741395135567023113659474580583, hi := -82741395135567023113659274580582 }
def xinvC_179 : Interval := { lo := 128231447271889075052125419264622, hi := 128231447271889075052125619264623 }
theorem p1C_ok_179 : checkIntervalSub p1C_179 (psiAtOneInt ⟨179, by decide⟩) = true := by decide +kernel
theorem d1C_ok_179 : checkIntervalSub d1C_179 (psiDerivAtOneInt ⟨179, by decide⟩) = true := by decide +kernel
theorem d50C_ok_179 : checkIntervalSub d50C_179 (psiDerivAt1_50Int ⟨179, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_179 : checkIntervalSub gm3C_179 (gMin3Int ⟨179, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_179 : checkIntervalSub xinvC_179 (xInvSqrtTwoPiList.getD 179 (ofInt 0)) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.PsiCache_02

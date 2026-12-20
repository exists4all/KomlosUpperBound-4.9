import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_02

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_060 : Interval := { lo := 72096049007773788416485394419961, hi := 72096049007773788418485394419962 }
def colGamma_060 : Interval := { lo := 27526449151410562737291622804203, hi := 27526449151410562739291622804204 }
theorem col_ok_060 : checkPairSub (colBeta_060, colGamma_060) (evalCol 60 speedList eList) = true := by decide +kernel

def colBeta_061 : Interval := { lo := 70131069335824675187392091189320, hi := 70131069335824675189392091189321 }
def colGamma_061 : Interval := { lo := 26941204375944183335985841885611, hi := 26941204375944183337985841885612 }
theorem col_ok_061 : checkPairSub (colBeta_061, colGamma_061) (evalCol 61 speedList eList) = true := by decide +kernel

def colBeta_062 : Interval := { lo := 68200155180059265919021933399220, hi := 68200155180059265921021933399221 }
def colGamma_062 : Interval := { lo := 26356685909191063377864776586203, hi := 26356685909191063379864776586204 }
theorem col_ok_062 : checkPairSub (colBeta_062, colGamma_062) (evalCol 62 speedList eList) = true := by decide +kernel

def colBeta_063 : Interval := { lo := 66305169475897009912430460866176, hi := 66305169475897009914430460866177 }
def colGamma_063 : Interval := { lo := 25773827381572465562112311437465, hi := 25773827381572465564112311437466 }
theorem col_ok_063 : checkPairSub (colBeta_063, colGamma_063) (evalCol 63 speedList eList) = true := by decide +kernel

def colBeta_064 : Interval := { lo := 64447633629334383219190235209812, hi := 64447633629334383221190235209813 }
def colGamma_064 : Interval := { lo := 25193546297825709537365116181956, hi := 25193546297825709539365116181957 }
theorem col_ok_064 : checkPairSub (colBeta_064, colGamma_064) (evalCol 64 speedList eList) = true := by decide +kernel

def colBeta_065 : Interval := { lo := 62628759841536378403970335546875, hi := 62628759841536378405970335546876 }
def colGamma_065 : Interval := { lo := 24616725344497361223315814348297, hi := 24616725344497361225315814348298 }
theorem col_ok_065 : checkPairSub (colBeta_065, colGamma_065) (evalCol 65 speedList eList) = true := by decide +kernel

def colBeta_066 : Interval := { lo := 60849489594717820868161696851818, hi := 60849489594717820870161696851819 }
def colGamma_066 : Interval := { lo := 24044202040384247018857112786423, hi := 24044202040384247020857112786424 }
theorem col_ok_066 : checkPairSub (colBeta_066, colGamma_066) (evalCol 66 speedList eList) = true := by decide +kernel

def colBeta_067 : Interval := { lo := 59110517547289161994307829140963, hi := 59110517547289161996307829140964 }
def colGamma_067 : Interval := { lo := 23476758650050446684186429269118, hi := 23476758650050446686186429269119 }
theorem col_ok_067 : checkPairSub (colBeta_067, colGamma_067) (evalCol 67 speedList eList) = true := by decide +kernel

def colBeta_068 : Interval := { lo := 57412314921258292566643267396913, hi := 57412314921258292568643267396914 }
def colGamma_068 : Interval := { lo := 22915115253608561055788349656435, hi := 22915115253608561057788349656436 }
theorem col_ok_068 : checkPairSub (colBeta_068, colGamma_068) (evalCol 68 speedList eList) = true := by decide +kernel

def colBeta_069 : Interval := { lo := 55755159964600596867921670602028, hi := 55755159964600596869921670602029 }
def colGamma_069 : Interval := { lo := 22359929816043551973319912811786, hi := 22359929816043551975319912811787 }
theorem col_ok_069 : checkPairSub (colBeta_069, colGamma_069) (evalCol 69 speedList eList) = true := by decide +kernel

def colBeta_070 : Interval := { lo := 54139158120959148650384162099806, hi := 54139158120959148652384162099807 }
def colGamma_070 : Interval := { lo := 21811796472838403493845186738833, hi := 21811796472838403495845186738834 }
theorem col_ok_070 : checkPairSub (colBeta_070, colGamma_070) (evalCol 70 speedList eList) = true := by decide +kernel

def colBeta_071 : Interval := { lo := 52564257913718164046313229544956, hi := 52564257913718164048313229544957 }
def colGamma_071 : Interval := { lo := 21271243764087446542353663169892, hi := 21271243764087446544353663169893 }
theorem col_ok_071 : checkPairSub (colBeta_071, colGamma_071) (evalCol 71 speedList eList) = true := by decide +kernel

def colBeta_072 : Interval := { lo := 51030280122438874982923005774403, hi := 51030280122438874984923005774404 }
def colGamma_072 : Interval := { lo := 20738740611303420756336546460691, hi := 20738740611303420758336546460692 }
theorem col_ok_072 : checkPairSub (colBeta_072, colGamma_072) (evalCol 72 speedList eList) = true := by decide +kernel

def colBeta_073 : Interval := { lo := 49536923059045048290470028899171, hi := 49536923059045048292470028899172 }
def colGamma_073 : Interval := { lo := 20214693941388252062539397158566, hi := 20214693941388252064539397158567 }
theorem col_ok_073 : checkPairSub (colBeta_073, colGamma_073) (evalCol 73 speedList eList) = true := by decide +kernel

def colBeta_074 : Interval := { lo := 48083788406640120288694468949128, hi := 48083788406640120290694468949129 }
def colGamma_074 : Interval := { lo := 19699455478609101999236809926524, hi := 19699455478609102001236809926525 }
theorem col_ok_074 : checkPairSub (colBeta_074, colGamma_074) (evalCol 74 speedList eList) = true := by decide +kernel

def colBeta_075 : Interval := { lo := 46670388019618213035235977620459, hi := 46670388019618213037235977620460 }
def colGamma_075 : Interval := { lo := 19193321996865285324224869971807, hi := 19193321996865285326224869971808 }
theorem col_ok_075 : checkPairSub (colBeta_075, colGamma_075) (evalCol 75 speedList eList) = true := by decide +kernel

def colBeta_076 : Interval := { lo := 45296160839946846326157389107987, hi := 45296160839946846328157389107988 }
def colGamma_076 : Interval := { lo := 18696540421049739584088611134239, hi := 18696540421049739586088611134240 }
theorem col_ok_076 : checkPairSub (colBeta_076, colGamma_076) (evalCol 76 speedList eList) = true := by decide +kernel

def colBeta_077 : Interval := { lo := 43960483432204871096073052129004, hi := 43960483432204871098073052129005 }
def colGamma_077 : Interval := { lo := 18209310852813986390298209673491, hi := 18209310852813986392298209673492 }
theorem col_ok_077 : checkPairSub (colBeta_077, colGamma_077) (evalCol 77 speedList eList) = true := by decide +kernel

def colBeta_078 : Interval := { lo := 42662679638118913687491550179270, hi := 42662679638118913689491550179271 }
def colGamma_078 : Interval := { lo := 17731789933375049160320925964776, hi := 17731789933375049162320925964777 }
theorem col_ok_078 : checkPairSub (colBeta_078, colGamma_078) (evalCol 78 speedList eList) = true := by decide +kernel

def colBeta_079 : Interval := { lo := 41402029689096367087352400900853, hi := 41402029689096367089352400900854 }
def colGamma_079 : Interval := { lo := 17264094184977229192449835648740, hi := 17264094184977229194449835648741 }
theorem col_ok_079 : checkPairSub (colBeta_079, colGamma_079) (evalCol 79 speedList eList) = true := by decide +kernel

def colBeta_080 : Interval := { lo := 40177778813037639841532362247693, hi := 40177778813037639843532362247694 }
def colGamma_080 : Interval := { lo := 16806303502971361298828837825104, hi := 16806303502971361300828837825105 }
theorem col_ok_080 : checkPairSub (colBeta_080, colGamma_080) (evalCol 80 speedList eList) = true := by decide +kernel

def colBeta_081 : Interval := { lo := 38989142848678017642065943797381, hi := 38989142848678017644065943797382 }
def colGamma_081 : Interval := { lo := 16358463703703600224711732371196, hi := 16358463703703600226711732371197 }
theorem col_ok_081 : checkPairSub (colBeta_081, colGamma_081) (evalCol 81 speedList eList) = true := by decide +kernel

def colBeta_082 : Interval := { lo := 37835320325224017304447477193329, hi := 37835320325224017306447477193330 }
def colGamma_082 : Interval := { lo := 15920592063643057900469104927264, hi := 15920592063643057902469104927265 }
theorem col_ok_082 : checkPairSub (colBeta_082, colGamma_082) (evalCol 82 speedList eList) = true := by decide +kernel

def colBeta_083 : Interval := { lo := 36715489236962778556677815812952, hi := 36715489236962778558677815812953 }
def colGamma_083 : Interval := { lo := 15492676409156873747323233394223, hi := 15492676409156873749323233394224 }
theorem col_ok_083 : checkPairSub (colBeta_083, colGamma_083) (evalCol 83 speedList eList) = true := by decide +kernel

def colBeta_084 : Interval := { lo := 35628819352148524939547042022343, hi := 35628819352148524941547042022344 }
def colGamma_084 : Interval := { lo := 15074681099396982446404989654180, hi := 15074681099396982448404989654181 }
theorem col_ok_084 : checkPairSub (colBeta_084, colGamma_084) (evalCol 84 speedList eList) = true := by decide +kernel

def colBeta_085 : Interval := { lo := 34574474289981053694622712074995, hi := 34574474289981053696622712074996 }
def colGamma_085 : Interval := { lo := 14666548412392428080330143368870, hi := 14666548412392428082330143368871 }
theorem col_ok_085 : checkPairSub (colBeta_085, colGamma_085) (evalCol 85 speedList eList) = true := by decide +kernel

def colBeta_086 : Interval := { lo := 33551615488710091685152068308282, hi := 33551615488710091687152068308283 }
def colGamma_086 : Interval := { lo := 14268201199727070744417998808506, hi := 14268201199727070746417998808507 }
theorem col_ok_086 : checkPairSub (colBeta_086, colGamma_086) (evalCol 86 speedList eList) = true := by decide +kernel

def colBeta_087 : Interval := { lo := 32559404783295699026278666134742, hi := 32559404783295699028278666134743 }
def colGamma_087 : Interval := { lo := 13879544665253180577151754760798, hi := 13879544665253180579151754760799 }
theorem col_ok_087 : checkPairSub (colBeta_087, colGamma_087) (evalCol 87 speedList eList) = true := by decide +kernel

def colBeta_088 : Interval := { lo := 31597007705589726984176715852545, hi := 31597007705589726986176715852546 }
def colGamma_088 : Interval := { lo := 13500468892058748860250676417374, hi := 13500468892058748862250676417375 }
theorem col_ok_088 : checkPairSub (colBeta_088, colGamma_088) (evalCol 88 speedList eList) = true := by decide +kernel

def colBeta_089 : Interval := { lo := 30663598526194015681630719602437, hi := 30663598526194015683630719602438 }
def colGamma_089 : Interval := { lo := 13130851350276469794180864608373, hi := 13130851350276469796180864608374 }
theorem col_ok_089 : checkPairSub (colBeta_089, colGamma_089) (evalCol 89 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_02

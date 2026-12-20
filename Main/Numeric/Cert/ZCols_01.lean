import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_01

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_030 : Interval := { lo := 111633543660405639725341997695214, hi := 111633543660405639727341997695215 }
def colGamma_030 : Interval := { lo := 42174688346610532639840943528153, hi := 42174688346610532641840943528154 }
theorem col_ok_030 : checkPairSub (colBeta_030, colGamma_030) (evalCol 30 speedList eList) = true := by decide +kernel

def colBeta_031 : Interval := { lo := 111627287340019296162740853217578, hi := 111627287340019296164740853217579 }
def colGamma_031 : Interval := { lo := 42169996664769536692146556315033, hi := 42169996664769536694146556315034 }
theorem col_ok_031 : checkPairSub (colBeta_031, colGamma_031) (evalCol 31 speedList eList) = true := by decide +kernel

def colBeta_032 : Interval := { lo := 111613856724118631661396955206815, hi := 111613856724118631663396955206816 }
def colGamma_032 : Interval := { lo := 42159925504484100448681640423940, hi := 42159925504484100450681640423941 }
theorem col_ok_032 : checkPairSub (colBeta_032, colGamma_032) (evalCol 32 speedList eList) = true := by decide +kernel

def colBeta_033 : Interval := { lo := 111587158593657036431134974551022, hi := 111587158593657036433134974551023 }
def colGamma_033 : Interval := { lo := 42139905431923955601129946230878, hi := 42139905431923955603129946230879 }
theorem col_ok_033 : checkPairSub (colBeta_033, colGamma_033) (evalCol 33 speedList eList) = true := by decide +kernel

def colBeta_034 : Interval := { lo := 111537567003882564294775733074140, hi := 111537567003882564296775733074141 }
def colGamma_034 : Interval := { lo := 42102720748241082770741679023798, hi := 42102720748241082772741679023799 }
theorem col_ok_034 : checkPairSub (colBeta_034, colGamma_034) (evalCol 34 speedList eList) = true := by decide +kernel

def colBeta_035 : Interval := { lo := 111450836028225829292653663069016, hi := 111450836028225829294653663069017 }
def colGamma_035 : Interval := { lo := 42037700844616100498101329765521, hi := 42037700844616100500101329765522 }
theorem col_ok_035 : checkPairSub (colBeta_035, colGamma_035) (evalCol 35 speedList eList) = true := by decide +kernel

def colBeta_036 : Interval := { lo := 111307126931825003876118383531463, hi := 111307126931825003878118383531464 }
def colGamma_036 : Interval := { lo := 41930010494586055118739609476857, hi := 41930010494586055120739609476858 }
theorem col_ok_036 : checkPairSub (colBeta_036, colGamma_036) (evalCol 36 speedList eList) = true := by decide +kernel

def colBeta_037 : Interval := { lo := 111080331096272192124213085498487, hi := 111080331096272192126213085498488 }
def colGamma_037 : Interval := { lo := 41760241397167354411604981745701, hi := 41760241397167354413604981745702 }
theorem col_ok_037 : checkPairSub (colBeta_037, colGamma_037) (evalCol 37 speedList eList) = true := by decide +kernel

def colBeta_038 : Interval := { lo := 110738097534889968513846175630354, hi := 110738097534889968515846175630355 }
def colGamma_038 : Interval := { lo := 41504734247853655261697288730520, hi := 41504734247853655263697288730521 }
theorem col_ok_038 : checkPairSub (colBeta_038, colGamma_038) (evalCol 38 speedList eList) = true := by decide +kernel

def colBeta_039 : Interval := { lo := 110243150201530124163859246880257, hi := 110243150201530124165859246880258 }
def colGamma_039 : Interval := { lo := 41137469168404061822240427462916, hi := 41137469168404061824240427462917 }
theorem col_ok_039 : checkPairSub (colBeta_039, colGamma_039) (evalCol 39 speedList eList) = true := by decide +kernel

def colBeta_040 : Interval := { lo := 109556945222412203463485589225719, hi := 109556945222412203465485589225720 }
def colGamma_040 : Interval := { lo := 40635097320412481623144275764118, hi := 40635097320412481625144275764119 }
theorem col_ok_040 : checkPairSub (colBeta_040, colGamma_040) (evalCol 40 speedList eList) = true := by decide +kernel

def colBeta_041 : Interval := { lo := 108646782891630770356768105663094, hi := 108646782891630770358768105663095 }
def colGamma_041 : Interval := { lo := 39986867609448303598291993692062, hi := 39986867609448303600291993692063 }
theorem col_ok_041 : checkPairSub (colBeta_041, colGamma_041) (evalCol 41 speedList eList) = true := by decide +kernel

def colBeta_042 : Interval := { lo := 107496494070170971540844411198601, hi := 107496494070170971542844411198602 }
def colGamma_042 : Interval := { lo := 39208679360569822031019446253639, hi := 39208679360569822033019446253640 }
theorem col_ok_042 : checkPairSub (colBeta_042, colGamma_042) (evalCol 42 speedList eList) = true := by decide +kernel

def colBeta_043 : Interval := { lo := 106115335646164287588895700162024, hi := 106115335646164287590895700162025 }
def colGamma_043 : Interval := { lo := 38349957967873993231862876570531, hi := 38349957967873993233862876570532 }
theorem col_ok_043 : checkPairSub (colBeta_043, colGamma_043) (evalCol 43 speedList eList) = true := by decide +kernel

def colBeta_044 : Interval := { lo := 104535924388899220621601817927423, hi := 104535924388899220623601817927424 }
def colGamma_044 : Interval := { lo := 37477968484017338491817568407320, hi := 37477968484017338493817568407321 }
theorem col_ok_044 : checkPairSub (colBeta_044, colGamma_044) (evalCol 44 speedList eList) = true := by decide +kernel

def colBeta_045 : Interval := { lo := 102800967264676858466529210541597, hi := 102800967264676858468529210541598 }
def colGamma_045 : Interval := { lo := 36646727489443373770169311378147, hi := 36646727489443373772169311378148 }
theorem col_ok_045 : checkPairSub (colBeta_045, colGamma_045) (evalCol 45 speedList eList) = true := by decide +kernel

def colBeta_046 : Interval := { lo := 100949814617047894138919541751623, hi := 100949814617047894140919541751624 }
def colGamma_046 : Interval := { lo := 35879740396075831080225945299839, hi := 35879740396075831082225945299840 }
theorem col_ok_046 : checkPairSub (colBeta_046, colGamma_046) (evalCol 46 speedList eList) = true := by decide +kernel

def colBeta_047 : Interval := { lo := 99013119821305489792557685161298, hi := 99013119821305489794557685161299 }
def colGamma_047 : Interval := { lo := 35175709641575751415572328704597, hi := 35175709641575751417572328704598 }
theorem col_ok_047 : checkPairSub (colBeta_047, colGamma_047) (evalCol 47 speedList eList) = true := by decide +kernel

def colBeta_048 : Interval := { lo := 97013539682001276561355481827782, hi := 97013539682001276563355481827783 }
def colGamma_048 : Interval := { lo := 34521996938641124497585707979384, hi := 34521996938641124499585707979385 }
theorem col_ok_048 : checkPairSub (colBeta_048, colGamma_048) (evalCol 48 speedList eList) = true := by decide +kernel

def colBeta_049 : Interval := { lo := 94968053258061854004771549324080, hi := 94968053258061854006771549324081 }
def colGamma_049 : Interval := { lo := 33903971072942839158687615796228, hi := 33903971072942839160687615796229 }
theorem col_ok_049 : checkPairSub (colBeta_049, colGamma_049) (evalCol 49 speedList eList) = true := by decide +kernel

def colBeta_050 : Interval := { lo := 92889937440948102710364854556249, hi := 92889937440948102712364854556250 }
def colGamma_050 : Interval := { lo := 33309054945856123041016816205488, hi := 33309054945856123043016816205489 }
theorem col_ok_050 : checkPairSub (colBeta_050, colGamma_050) (evalCol 50 speedList eList) = true := by decide +kernel

def colBeta_051 : Interval := { lo := 90790035258391928183518156421017, hi := 90790035258391928185518156421018 }
def colGamma_051 : Interval := { lo := 32727720165197887933105103786693, hi := 32727720165197887935105103786694 }
theorem col_ok_051 : checkPairSub (colBeta_051, colGamma_051) (evalCol 51 speedList eList) = true := by decide +kernel

def colBeta_052 : Interval := { lo := 88677514386588591900285584620599, hi := 88677514386588591902285584620600 }
def colGamma_052 : Interval := { lo := 32153257116811538090317198924688, hi := 32153257116811538092317198924689 }
theorem col_ok_052 : checkPairSub (colBeta_052, colGamma_052) (evalCol 52 speedList eList) = true := by decide +kernel

def colBeta_053 : Interval := { lo := 86560291649664275341221891281634, hi := 86560291649664275343221891281635 }
def colGamma_053 : Interval := { lo := 31581201893482289276177413754222, hi := 31581201893482289278177413754223 }
theorem col_ok_053 : checkPairSub (colBeta_053, colGamma_053) (evalCol 53 speedList eList) = true := by decide +kernel

def colBeta_054 : Interval := { lo := 84445292691105272938190333900041, hi := 84445292691105272940190333900042 }
def colGamma_054 : Interval := { lo := 31008772843605151750652886336155, hi := 31008772843605151752652886336156 }
theorem col_ok_054 : checkPairSub (colBeta_054, colGamma_054) (evalCol 54 speedList eList) = true := by decide +kernel

def colBeta_055 : Interval := { lo := 82338608893205674229012611921505, hi := 82338608893205674231012611921506 }
def colGamma_055 : Interval := { lo := 30434405862017704047619803723863, hi := 30434405862017704049619803723864 }
theorem col_ok_055 : checkPairSub (colBeta_055, colGamma_055) (evalCol 55 speedList eList) = true := by decide +kernel

def colBeta_056 : Interval := { lo := 80245599185082156547292210048517, hi := 80245599185082156549292210048518 }
def colGamma_056 : Interval := { lo := 29857399130137484630393450994677, hi := 29857399130137484632393450994678 }
theorem col_ok_056 : checkPairSub (colBeta_056, colGamma_056) (evalCol 56 speedList eList) = true := by decide +kernel

def colBeta_057 : Interval := { lo := 78170978649899593594294089826650, hi := 78170978649899593596294089826651 }
def colGamma_057 : Interval := { lo := 29277656047504665934475559091883, hi := 29277656047504665936475559091884 }
theorem col_ok_057 : checkPairSub (colBeta_057, colGamma_057) (evalCol 57 speedList eList) = true := by decide +kernel

def colBeta_058 : Interval := { lo := 76118873482321914903268242179581, hi := 76118873482321914905268242179582 }
def colGamma_058 : Interval := { lo := 28695493728753116981503010478068, hi := 28695493728753116983503010478069 }
theorem col_ok_058 : checkPairSub (colBeta_058, colGamma_058) (evalCol 58 speedList eList) = true := by decide +kernel

def colBeta_059 : Interval := { lo := 74092865080145299526384875391558, hi := 74092865080145299528384875391559 }
def colGamma_059 : Interval := { lo := 28111502178045459839555561381930, hi := 28111502178045459841555561381931 }
theorem col_ok_059 : checkPairSub (colBeta_059, colGamma_059) (evalCol 59 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_01

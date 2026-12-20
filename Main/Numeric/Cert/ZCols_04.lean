import Main.Numeric.Interval
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE

namespace KomlosConjecture.Numeric.Cert.ZCols_04

open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE

def colBeta_120 : Interval := { lo := 12260595457295217971419016314610, hi := 12260595457295217973419016314611 }
def colGamma_120 : Interval := { lo := 5468708903886124267687888842193, hi := 5468708903886124269687888842194 }
theorem col_ok_120 : checkPairSub (colBeta_120, colGamma_120) (evalCol 120 speedList eList) = true := by decide +kernel

def colBeta_121 : Interval := { lo := 11907237852326982401714966193197, hi := 11907237852326982403714966193198 }
def colGamma_121 : Interval := { lo := 5314957945937371860104638357186, hi := 5314957945937371862104638357187 }
theorem col_ok_121 : checkPairSub (colBeta_121, colGamma_121) (evalCol 121 speedList eList) = true := by decide +kernel

def colBeta_122 : Interval := { lo := 11564133180531548089855139522128, hi := 11564133180531548091855139522129 }
def colGamma_122 : Interval := { lo := 5165441533868766882605168707949, hi := 5165441533868766884605168707950 }
theorem col_ok_122 : checkPairSub (colBeta_122, colGamma_122) (evalCol 122 speedList eList) = true := by decide +kernel

def colBeta_123 : Interval := { lo := 11230959514245223819115162904226, hi := 11230959514245223821115162904227 }
def colGamma_123 : Interval := { lo := 5020039691439972123359424772452, hi := 5020039691439972125359424772453 }
theorem col_ok_123 : checkPairSub (colBeta_123, colGamma_123) (evalCol 123 speedList eList) = true := by decide +kernel

def colBeta_124 : Interval := { lo := 10907407424226036260816237932992, hi := 10907407424226036262816237932993 }
def colGamma_124 : Interval := { lo := 4878636474782721359920292182471, hi := 4878636474782721361920292182472 }
theorem col_ok_124 : checkPairSub (colBeta_124, colGamma_124) (evalCol 124 speedList eList) = true := by decide +kernel

def colBeta_125 : Interval := { lo := 10593179203001920216783364267512, hi := 10593179203001920218783364267513 }
def colGamma_125 : Interval := { lo := 4741119624689573086533142508234, hi := 4741119624689573088533142508235 }
theorem col_ok_125 : checkPairSub (colBeta_125, colGamma_125) (evalCol 125 speedList eList) = true := by decide +kernel

def colBeta_126 : Interval := { lo := 10287985259658330560598678716721, hi := 10287985259658330562598678716722 }
def colGamma_126 : Interval := { lo := 4607379251826157147965968814774, hi := 4607379251826157149965968814775 }
theorem col_ok_126 : checkPairSub (colBeta_126, colGamma_126) (evalCol 126 speedList eList) = true := by decide +kernel

def colBeta_127 : Interval := { lo := 9991545572254498089956061476230, hi := 9991545572254498091956061476231 }
def colGamma_127 : Interval := { lo := 4477308262650043840370445800128, hi := 4477308262650043842370445800129 }
theorem col_ok_127 : checkPairSub (colBeta_127, colGamma_127) (evalCol 127 speedList eList) = true := by decide +kernel

def colBeta_128 : Interval := { lo := 9703590751346540688140020597854, hi := 9703590751346540690140020597855 }
def colGamma_128 : Interval := { lo := 4350803259092125947243849622914, hi := 4350803259092125949243849622915 }
theorem col_ok_128 : checkPairSub (colBeta_128, colGamma_128) (evalCol 128 speedList eList) = true := by decide +kernel

def colBeta_129 : Interval := { lo := 9423860113400030016357663461926, hi := 9423860113400030018357663461927 }
def colGamma_129 : Interval := { lo := 4227763554658247710509900469236, hi := 4227763554658247712509900469237 }
theorem col_ok_129 : checkPairSub (colBeta_129, colGamma_129) (evalCol 129 speedList eList) = true := by decide +kernel

def colBeta_130 : Interval := { lo := 9152102185868122650065273406586, hi := 9152102185868122652065273406587 }
def colGamma_130 : Interval := { lo := 4108091538337413414605345210117, hi := 4108091538337413416605345210118 }
theorem col_ok_130 : checkPairSub (colBeta_130, colGamma_130) (evalCol 130 speedList eList) = true := by decide +kernel

def colBeta_131 : Interval := { lo := 8888072086946886905023128099047, hi := 8888072086946886907023128099048 }
def colGamma_131 : Interval := { lo := 3991691571420146634719774798689, hi := 3991691571420146636719774798690 }
theorem col_ok_131 : checkPairSub (colBeta_131, colGamma_131) (evalCol 131 speedList eList) = true := by decide +kernel

def colBeta_132 : Interval := { lo := 8631535420952996408150831386217, hi := 8631535420952996410150831386218 }
def colGamma_132 : Interval := { lo := 3878471773964892659721556891557, hi := 3878471773964892661721556891558 }
theorem col_ok_132 : checkPairSub (colBeta_132, colGamma_132) (evalCol 132 speedList eList) = true := by decide +kernel

def colBeta_133 : Interval := { lo := 8382264398989256324336286083094, hi := 8382264398989256326336286083095 }
def colGamma_133 : Interval := { lo := 3768342384578918781403065842700, hi := 3768342384578918783403065842701 }
theorem col_ok_133 : checkPairSub (colBeta_133, colGamma_133) (evalCol 133 speedList eList) = true := by decide +kernel

def colBeta_134 : Interval := { lo := 8140038161460486023607286439108, hi := 8140038161460486025607286439109 }
def colGamma_134 : Interval := { lo := 3661215940847447278972342644551, hi := 3661215940847447280972342644552 }
theorem col_ok_134 : checkPairSub (colBeta_134, colGamma_134) (evalCol 134 speedList eList) = true := by decide +kernel

def colBeta_135 : Interval := { lo := 7904645306629666014801736283604, hi := 7904645306629666016801736283605 }
def colGamma_135 : Interval := { lo := 3557008449158227108234366030965, hi := 3557008449158227110234366030966 }
theorem col_ok_135 : checkPairSub (colBeta_135, colGamma_135) (evalCol 135 speedList eList) = true := by decide +kernel

def colBeta_136 : Interval := { lo := 7675879894226886907022594337725, hi := 7675879894226886909022594337726 }
def colGamma_136 : Interval := { lo := 3455637614312962112578307264102, hi := 3455637614312962114578307264103 }
theorem col_ok_136 : checkPairSub (colBeta_136, colGamma_136) (evalCol 136 speedList eList) = true := by decide +kernel

def colBeta_137 : Interval := { lo := 7453542715542459929207112195802, hi := 7453542715542459931207112195803 }
def colGamma_137 : Interval := { lo := 3357023650451616797390644852758, hi := 3357023650451616799390644852759 }
theorem col_ok_137 : checkPairSub (colBeta_137, colGamma_137) (evalCol 137 speedList eList) = true := by decide +kernel

def colBeta_138 : Interval := { lo := 7237442644590525646669915547032, hi := 7237442644590525648669915547033 }
def colGamma_138 : Interval := { lo := 3261089611050453208758348505143, hi := 3261089611050453210758348505144 }
theorem col_ok_138 : checkPairSub (colBeta_138, colGamma_138) (evalCol 138 speedList eList) = true := by decide +kernel

def colBeta_139 : Interval := { lo := 7027393129647370160484495990620, hi := 7027393129647370162484495990621 }
def colGamma_139 : Interval := { lo := 3167760141108243652512084737383, hi := 3167760141108243654512084737384 }
theorem col_ok_139 : checkPairSub (colBeta_139, colGamma_139) (evalCol 139 speedList eList) = true := by decide +kernel

def colBeta_140 : Interval := { lo := 6823215124854032237364250688709, hi := 6823215124854032239364250688710 }
def colGamma_140 : Interval := { lo := 3076962676478931384739523692705, hi := 3076962676478931386739523692706 }
theorem col_ok_140 : checkPairSub (colBeta_140, colGamma_140) (evalCol 140 speedList eList) = true := by decide +kernel

def colBeta_141 : Interval := { lo := 6624733989980013234013718784062, hi := 6624733989980013236013718784063 }
def colGamma_141 : Interval := { lo := 2988626134075342993447113791749, hi := 2988626134075342995447113791750 }
theorem col_ok_141 : checkPairSub (colBeta_141, colGamma_141) (evalCol 141 speedList eList) = true := by decide +kernel

def colBeta_142 : Interval := { lo := 6431783157973355268656615709786, hi := 6431783157973355270656615709787 }
def colGamma_142 : Interval := { lo := 2902682533063445520699818662223, hi := 2902682533063445522699818662224 }
theorem col_ok_142 : checkPairSub (colBeta_142, colGamma_142) (evalCol 142 speedList eList) = true := by decide +kernel

def colBeta_143 : Interval := { lo := 6244199743319753191472839832866, hi := 6244199743319753193472839832867 }
def colGamma_143 : Interval := { lo := 2819065165616504140223088709935, hi := 2819065165616504142223088709936 }
theorem col_ok_143 : checkPairSub (colBeta_143, colGamma_143) (evalCol 143 speedList eList) = true := by decide +kernel

def colBeta_144 : Interval := { lo := 6061826035038848986557146236518, hi := 6061826035038848988557146236519 }
def colGamma_144 : Interval := { lo := 2737709253076421920942657299994, hi := 2737709253076421922942657299995 }
theorem col_ok_144 : checkPairSub (colBeta_144, colGamma_144) (evalCol 144 speedList eList) = true := by decide +kernel

def colBeta_145 : Interval := { lo := 5884510264154165233340562015461, hi := 5884510264154165235340562015462 }
def colGamma_145 : Interval := { lo := 2658552170261122392592617932383, hi := 2658552170261122394592617932384 }
theorem col_ok_145 : checkPairSub (colBeta_145, colGamma_145) (evalCol 145 speedList eList) = true := by decide +kernel

def colBeta_146 : Interval := { lo := 5712106273947366167512731202116, hi := 5712106273947366169512731202117 }
def colGamma_146 : Interval := { lo := 2581533630845051732403817287436, hi := 2581533630845051734403817287437 }
theorem col_ok_146 : checkPairSub (colBeta_146, colGamma_146) (evalCol 146 speedList eList) = true := by decide +kernel

def colBeta_147 : Interval := { lo := 5544470753403745651647046946806, hi := 5544470753403745653647046946807 }
def colGamma_147 : Interval := { lo := 2506594113350012971810412995631, hi := 2506594113350012973810412995632 }
theorem col_ok_147 : checkPairSub (colBeta_147, colGamma_147) (evalCol 147 speedList eList) = true := by decide +kernel

def colBeta_148 : Interval := { lo := 5381466270176591682073713555035, hi := 5381466270176591684073713555036 }
def colGamma_148 : Interval := { lo := 2433676590120027239724977392550, hi := 2433676590120027241724977392551 }
theorem col_ok_148 : checkPairSub (colBeta_148, colGamma_148) (evalCol 148 speedList eList) = true := by decide +kernel

def colBeta_149 : Interval := { lo := 5222960270516737874551423908266, hi := 5222960270516737876551423908267 }
def colGamma_149 : Interval := { lo := 2362725761027668394429393934611, hi := 2362725761027668396429393934612 }
theorem col_ok_149 : checkPairSub (colBeta_149, colGamma_149) (evalCol 149 speedList eList) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.ZCols_04

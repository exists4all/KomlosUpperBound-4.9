import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Numeric.Cert.PsiIntervals
import Main.Numeric.Cert.ZColTheory

namespace KomlosConjecture.Numeric.Cert.PsiCache_03

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.Cert.PsiIntervals
open KomlosConjecture.Numeric.Cert.ZColTheory

def p1C_180 : Interval := { lo := 173096690167740550437789752123561, hi := 173096690167740550437789952123562 }
def d1C_180 : Interval := { lo := 124539655181224714431032345867022, hi := 124539655181224714431032545867023 }
def d50C_180 : Interval := { lo := 89202985084587324522062949989639, hi := 89202985084587324522063149989640 }
def gm3C_180 : Interval := { lo := -83306771945059102177642959951710, hi := -83306771945059102177642759951709 }
def xinvC_180 : Interval := { lo := 130497384492757797663488279846005, hi := 130497384492757797663488479846006 }
theorem p1C_ok_180 : checkIntervalSub p1C_180 (psiAtOneInt ⟨180, by decide⟩) = true := by decide +kernel
theorem d1C_ok_180 : checkIntervalSub d1C_180 (psiDerivAtOneInt ⟨180, by decide⟩) = true := by decide +kernel
theorem d50C_ok_180 : checkIntervalSub d50C_180 (psiDerivAt1_50Int ⟨180, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_180 : checkIntervalSub gm3C_180 (gMin3Int ⟨180, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_180 : checkIntervalSub xinvC_180 (xInvSqrtTwoPiList.getD 180 (ofInt 0)) = true := by decide +kernel

def p1C_181 : Interval := { lo := 177530773719722147481746052011645, hi := 177530773719722147481746252011646 }
def d1C_181 : Interval := { lo := 126960275159195645892746531540895, hi := 126960275159195645892746731540896 }
def d50C_181 : Interval := { lo := 98444982962217687557713235512555, hi := 98444982962217687557713435512556 }
def gm3C_181 : Interval := { lo := -83858109276111681154063826409106, hi := -83858109276111681154063626409105 }
def xinvC_181 : Interval := { lo := 132818588475111123265372185807422, hi := 132818588475111123265372385807423 }
theorem p1C_ok_181 : checkIntervalSub p1C_181 (psiAtOneInt ⟨181, by decide⟩) = true := by decide +kernel
theorem d1C_ok_181 : checkIntervalSub d1C_181 (psiDerivAtOneInt ⟨181, by decide⟩) = true := by decide +kernel
theorem d50C_ok_181 : checkIntervalSub d50C_181 (psiDerivAt1_50Int ⟨181, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_181 : checkIntervalSub gm3C_181 (gMin3Int ⟨181, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_181 : checkIntervalSub xinvC_181 (xInvSqrtTwoPiList.getD 181 (ofInt 0)) = true := by decide +kernel

def p1C_182 : Interval := { lo := 182081598133482171316167655350095, hi := 182081598133482171316167855350096 }
def d1C_182 : Interval := { lo := 129437362306736429628933133689657, hi := 129437362306736429628933333689658 }
def d50C_182 : Interval := { lo := 108408996316939179790260243556834, hi := 108408996316939179790260443556835 }
def gm3C_182 : Interval := { lo := -84395671883657590411836699131058, hi := -84395671883657590411836499131057 }
def xinvC_182 : Interval := { lo := 135197106136041074190759398088873, hi := 135197106136041074190759598088874 }
theorem p1C_ok_182 : checkIntervalSub p1C_182 (psiAtOneInt ⟨182, by decide⟩) = true := by decide +kernel
theorem d1C_ok_182 : checkIntervalSub d1C_182 (psiDerivAtOneInt ⟨182, by decide⟩) = true := by decide +kernel
theorem d50C_ok_182 : checkIntervalSub d50C_182 (psiDerivAt1_50Int ⟨182, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_182 : checkIntervalSub gm3C_182 (gMin3Int ⟨182, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_182 : checkIntervalSub xinvC_182 (xInvSqrtTwoPiList.getD 182 (ofInt 0)) = true := by decide +kernel

def p1C_183 : Interval := { lo := 186753432769076588558976376707321, hi := 186753432769076588558976576707322 }
def d1C_183 : Interval := { lo := 131973072070560504810680032766545, hi := 131973072070560504810680232766546 }
def d50C_183 : Interval := { lo := 119130354639230475008822049471286, hi := 119130354639230475008822249471287 }
def gm3C_183 : Interval := { lo := -84919721170972359086015951712073, hi := -84919721170972359086015751712072 }
def xinvC_183 : Interval := { lo := 137635086738494273889281290677361, hi := 137635086738494273889281490677362 }
theorem p1C_ok_183 : checkIntervalSub p1C_183 (psiAtOneInt ⟨183, by decide⟩) = true := by decide +kernel
theorem d1C_ok_183 : checkIntervalSub d1C_183 (psiDerivAtOneInt ⟨183, by decide⟩) = true := by decide +kernel
theorem d50C_ok_183 : checkIntervalSub d50C_183 (psiDerivAt1_50Int ⟨183, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_183 : checkIntervalSub gm3C_183 (gMin3Int ⟨183, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_183 : checkIntervalSub xinvC_183 (xInvSqrtTwoPiList.getD 183 (ofInt 0)) = true := by decide +kernel

def p1C_184 : Interval := { lo := 191550765101858597846082745258360, hi := 191550765101858597846082945258361 }
def d1C_184 : Interval := { lo := 134569668810507163068117543329663, hi := 134569668810507163068117743329664 }
def d50C_184 : Interval := { lo := 130644774352727908882823944906791, hi := 130644774352727908882824144906792 }
def gm3C_184 : Interval := { lo := -85430515120842430296043701316125, hi := -85430515120842430296043501316124 }
def xinvC_184 : Interval := { lo := 140134788368857681175107534976950, hi := 140134788368857681175107734976951 }
theorem p1C_ok_184 : checkIntervalSub p1C_184 (psiAtOneInt ⟨184, by decide⟩) = true := by decide +kernel
theorem d1C_ok_184 : checkIntervalSub d1C_184 (psiDerivAtOneInt ⟨184, by decide⟩) = true := by decide +kernel
theorem d50C_ok_184 : checkIntervalSub d50C_184 (psiDerivAt1_50Int ⟨184, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_184 : checkIntervalSub gm3C_184 (gMin3Int ⟨184, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_184 : checkIntervalSub xinvC_184 (xInvSqrtTwoPiList.getD 184 (ofInt 0)) = true := by decide +kernel

def p1C_185 : Interval := { lo := 196478314666890166499829259386754, hi := 196478314666890166499829459386755 }
def d1C_185 : Interval := { lo := 137229532766257871090448570945036, hi := 137229532766257871090448770945037 }
def d50C_185 : Interval := { lo := 142988326090032743808482192004360, hi := 142988326090032743808482392004361 }
def gm3C_185 : Interval := { lo := -85928308236571488693798642644985, hi := -85928308236571488693798442644984 }
def xinvC_185 : Interval := { lo := 142698584912820150186211375284221, hi := 142698584912820150186211575284222 }
theorem p1C_ok_185 : checkIntervalSub p1C_185 (psiAtOneInt ⟨185, by decide⟩) = true := by decide +kernel
theorem d1C_ok_185 : checkIntervalSub d1C_185 (psiDerivAtOneInt ⟨185, by decide⟩) = true := by decide +kernel
theorem d50C_ok_185 : checkIntervalSub d50C_185 (psiDerivAt1_50Int ⟨185, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_185 : checkIntervalSub gm3C_185 (gMin3Int ⟨185, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_185 : checkIntervalSub xinvC_185 (xInvSqrtTwoPiList.getD 185 (ofInt 0)) = true := by decide +kernel

def p1C_186 : Interval := { lo := 201541048090550954097872130858452, hi := 201541048090550954097872330858453 }
def d1C_186 : Interval := { lo := 139955167568126165127540887136523, hi := 139955167568126165127541087136524 }
def d50C_186 : Interval := { lo := 156197408659515575833061934996677, hi := 156197408659515575833062134996678 }
def gm3C_186 : Interval := { lo := -86413351492133759776118696329978, hi := -86413351492133759776118496329977 }
def xinvC_186 : Interval := { lo := 145328973574807618392408821833239, hi := 145328973574807618392409021833240 }
theorem p1C_ok_186 : checkIntervalSub p1C_186 (psiAtOneInt ⟨186, by decide⟩) = true := by decide +kernel
theorem d1C_ok_186 : checkIntervalSub d1C_186 (psiDerivAtOneInt ⟨186, by decide⟩) = true := by decide +kernel
theorem d50C_ok_186 : checkIntervalSub d50C_186 (psiDerivAt1_50Int ⟨186, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_186 : checkIntervalSub gm3C_186 (gMin3Int ⟨186, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_186 : checkIntervalSub xinvC_186 (xInvSqrtTwoPiList.getD 186 (ofInt 0)) = true := by decide +kernel

def p1C_187 : Interval := { lo := 206744195309481567520786138986752, hi := 206744195309481567520786338986753 }
def d1C_187 : Interval := { lo := 142749208341962466690203884472914, hi := 142749208341962466690204084472915 }
def d50C_187 : Interval := { lo := 170308730564439525232540278401252, hi := 170308730564439525232540478401253 }
def gm3C_187 : Interval := { lo := -86885892290824355353049570097417, hi := -86885892290824355353049370097416 }
def xinvC_187 : Interval := { lo := 148028582991057914709295674870389, hi := 148028582991057914709295874870390 }
theorem p1C_ok_187 : checkIntervalSub p1C_187 (psiAtOneInt ⟨187, by decide⟩) = true := by decide +kernel
theorem d1C_ok_187 : checkIntervalSub d1C_187 (psiDerivAtOneInt ⟨187, by decide⟩) = true := by decide +kernel
theorem d50C_ok_187 : checkIntervalSub d50C_187 (psiDerivAt1_50Int ⟨187, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_187 : checkIntervalSub gm3C_187 (gMin3Int ⟨187, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_187 : checkIntervalSub xinvC_187 (xInvSqrtTwoPiList.getD 187 (ofInt 0)) = true := by decide +kernel

def p1C_188 : Interval := { lo := 212093267087678365942521656475699, hi := 212093267087678365942521856475700 }
def d1C_188 : Interval := { lo := 145614430463556716838845605375298, hi := 145614430463556716838845805375299 }
def d50C_188 : Interval := { lo := 185359299927092490573975266598253, hi := 185359299927092490573975466598254 }
def gm3C_188 : Interval := { lo := -87346174431795724434581524792915, hi := -87346174431795724434581324792914 }
def xinvC_188 : Interval := { lo := 150800181991741552261299510655196, hi := 150800181991741552261299710655197 }
theorem p1C_ok_188 : checkIntervalSub p1C_188 (psiAtOneInt ⟨188, by decide⟩) = true := by decide +kernel
theorem d1C_ok_188 : checkIntervalSub d1C_188 (psiDerivAtOneInt ⟨188, by decide⟩) = true := by decide +kernel
theorem d50C_ok_188 : checkIntervalSub d50C_188 (psiDerivAt1_50Int ⟨188, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_188 : checkIntervalSub gm3C_188 (gMin3Int ⟨188, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_188 : checkIntervalSub xinvC_188 (xInvSqrtTwoPiList.getD 188 (ofInt 0)) = true := by decide +kernel

def p1C_189 : Interval := { lo := 217594073954536349831885482667186, hi := 217594073954536349831885682667187 }
def d1C_189 : Interval := { lo := 148553759023912725189192402523409, hi := 148553759023912725189192602523410 }
def d50C_189 : Interval := { lo := 201386423663926041468923347094968, hi := 201386423663926041468923547094969 }
def gm3C_189 : Interval := { lo := -87794438083906128821827049761531, hi := -87794438083906128821826849761530 }
def xinvC_189 : Interval := { lo := 153646689073524747584979125785538, hi := 153646689073524747584979325785539 }
theorem p1C_ok_189 : checkIntervalSub p1C_189 (psiAtOneInt ⟨189, by decide⟩) = true := by decide +kernel
theorem d1C_ok_189 : checkIntervalSub d1C_189 (psiDerivAtOneInt ⟨189, by decide⟩) = true := by decide +kernel
theorem d50C_ok_189 : checkIntervalSub d50C_189 (psiDerivAt1_50Int ⟨189, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_189 : checkIntervalSub gm3C_189 (gMin3Int ⟨189, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_189 : checkIntervalSub xinvC_189 (xInvSqrtTwoPiList.getD 189 (ofInt 0)) = true := by decide +kernel

def p1C_190 : Interval := { lo := 223252746700092969845812981077526, hi := 223252746700092969845813181077527 }
def d1C_190 : Interval := { lo := 151570279073497554674295815973912, hi := 151570279073497554674296015973913 }
def d50C_190 : Interval := { lo := 218427716754349436700942750174547, hi := 218427716754349436700942950174548 }
def gm3C_190 : Interval := { lo := -88230919766340899748241785416519, hi := -88230919766340899748241585416518 }
def xinvC_190 : Interval := { lo := 156571182650699263328485579686575, hi := 156571182650699263328485779686576 }
theorem p1C_ok_190 : checkIntervalSub p1C_190 (psiAtOneInt ⟨190, by decide⟩) = true := by decide +kernel
theorem d1C_ok_190 : checkIntervalSub d1C_190 (psiDerivAtOneInt ⟨190, by decide⟩) = true := by decide +kernel
theorem d50C_ok_190 : checkIntervalSub d50C_190 (psiDerivAt1_50Int ⟨190, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_190 : checkIntervalSub gm3C_190 (gMin3Int ⟨190, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_190 : checkIntervalSub xinvC_190 (xInvSqrtTwoPiList.getD 190 (ofInt 0)) = true := by decide +kernel

def p1C_191 : Interval := { lo := 229075758578864110401151260792647, hi := 229075758578864110401151460792648 }
def d1C_191 : Interval := { lo := 154667246721139682776490201238220, hi := 154667246721139682776490401238221 }
def d50C_191 : Interval := { lo := 236521122447290787220014727212446, hi := 236521122447290787220014927212447 }
def gm3C_191 : Interval := { lo := -88655852335500144443633789692456, hi := -88655852335500144443633589692455 }
def xinvC_191 : Interval := { lo := 159576912160573071175978323973752, hi := 159576912160573071175978523973753 }
theorem p1C_ok_191 : checkIntervalSub p1C_191 (psiAtOneInt ⟨191, by decide⟩) = true := by decide +kernel
theorem d1C_ok_191 : checkIntervalSub d1C_191 (psiDerivAtOneInt ⟨191, by decide⟩) = true := by decide +kernel
theorem d50C_ok_191 : checkIntervalSub d50C_191 (psiDerivAt1_50Int ⟨191, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_191 : checkIntervalSub gm3C_191 (gMin3Int ⟨191, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_191 : checkIntervalSub xinvC_191 (xInvSqrtTwoPiList.getD 191 (ofInt 0)) = true := by decide +kernel

def p1C_192 : Interval := { lo := 235069949390720950846063268494123, hi := 235069949390720950846063468494124 }
def d1C_192 : Interval := { lo := 157848101171779553471129817937800, hi := 157848101171779553471130017937801 }
def d50C_192 : Interval := { lo := 255704944257453522132991200172355, hi := 255704944257453522132991400172356 }
def gm3C_192 : Interval := { lo := -89069464977677654400882574354912, hi := -89069464977677654400882374354911 }
def xinvC_192 : Interval := { lo := 162667310107344732765653962466202, hi := 162667310107344732765654162466203 }
theorem p1C_ok_192 : checkIntervalSub p1C_192 (psiAtOneInt ⟨192, by decide⟩) = true := by decide +kernel
theorem d1C_ok_192 : checkIntervalSub d1C_192 (psiDerivAtOneInt ⟨192, by decide⟩) = true := by decide +kernel
theorem d50C_ok_192 : checkIntervalSub d50C_192 (psiDerivAt1_50Int ⟨192, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_192 : checkIntervalSub gm3C_192 (gMin3Int ⟨192, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_192 : checkIntervalSub xinvC_192 (xInvSqrtTwoPiList.getD 192 (ofInt 0)) = true := by decide +kernel

def p1C_193 : Interval := { lo := 241242551626507026088252917779249, hi := 241242551626507026088253117779250 }
def d1C_193 : Interval := { lo := 161116477796902535189812778516880, hi := 161116477796902535189812978516881 }
def d50C_193 : Interval := { lo := 276017890618987699026827685923336, hi := 276017890618987699026827885923337 }
def gm3C_193 : Interval := { lo := -89471983207085111773465808738675, hi := -89471983207085111773465608738674 }
def xinvC_193 : Interval := { lo := 165846005138309870400748904915578, hi := 165846005138309870400749104915579 }
theorem p1C_ok_193 : checkIntervalSub p1C_193 (psiAtOneInt ⟨193, by decide⟩) = true := by decide +kernel
theorem d1C_ok_193 : checkIntervalSub d1C_193 (psiDerivAtOneInt ⟨193, by decide⟩) = true := by decide +kernel
theorem d50C_ok_193 : checkIntervalSub d50C_193 (psiDerivAt1_50Int ⟨193, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_193 : checkIntervalSub gm3C_193 (gMin3Int ⟨193, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_193 : checkIntervalSub xinvC_193 (xInvSqrtTwoPiList.getD 193 (ofInt 0)) = true := by decide +kernel

def p1C_194 : Interval := { lo := 247601218887856443946164953383878, hi := 247601218887856443946165153383879 }
def d1C_194 : Interval := { lo := 164476222342366154325391598079154, hi := 164476222342366154325391798079155 }
def d50C_194 : Interval := { lo := 297499133089784605331832243916881, hi := 297499133089784605331832443916882 }
def gm3C_194 : Interval := { lo := -89863628868803384524325220094540, hi := -89863628868803384524325020094539 }
def xinvC_194 : Interval := { lo := 169116836257129069996281381928705, hi := 169116836257129069996281581928706 }
theorem p1C_ok_194 : checkIntervalSub p1C_194 (psiAtOneInt ⟨194, by decide⟩) = true := by decide +kernel
theorem d1C_ok_194 : checkIntervalSub d1C_194 (psiDerivAtOneInt ⟨194, by decide⟩) = true := by decide +kernel
theorem d50C_ok_194 : checkIntervalSub d50C_194 (psiDerivAt1_50Int ⟨194, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_194 : checkIntervalSub gm3C_194 (gMin3Int ⟨194, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_194 : checkIntervalSub xinvC_194 (xInvSqrtTwoPiList.getD 194 (ofInt 0)) = true := by decide +kernel

def p1C_195 : Interval := { lo := 254154056815316130604073199870437, hi := 254154056815316130604073399870438 }
def d1C_195 : Interval := { lo := 167931406390655414937542127697625, hi := 167931406390655414937542327697626 }
def d50C_195 : Interval := { lo := 320188379036634405810462795196396, hi := 320188379036634405810462995196397 }
def gm3C_195 : Interval := { lo := -90244620146268828945493963840804, hi := -90244620146268828945493763840803 }
def xinvC_195 : Interval := { lo := 172483868291207657815211872971629, hi := 172483868291207657815212072971630 }
theorem p1C_ok_195 : checkIntervalSub p1C_195 (psiAtOneInt ⟨195, by decide⟩) = true := by decide +kernel
theorem d1C_ok_195 : checkIntervalSub d1C_195 (psiDerivAtOneInt ⟨195, by decide⟩) = true := by decide +kernel
theorem d50C_ok_195 : checkIntervalSub d50C_195 (psiDerivAt1_50Int ⟨195, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_195 : checkIntervalSub gm3C_195 (gMin3Int ⟨195, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_195 : checkIntervalSub xinvC_195 (xInvSqrtTwoPiList.getD 195 (ofInt 0)) = true := by decide +kernel

def p1C_196 : Interval := { lo := 260909656786827056080853478590295, hi := 260909656786827056080853678590296 }
def d1C_196 : Interval := { lo := 171486344208576989771524559865014, hi := 171486344208576989771524759865015 }
def d50C_196 : Interval := { lo := 344125959782057542502204660463843, hi := 344125959782057542502204860463844 }
def gm3C_196 : Interval := { lo := -90615171572927160730187454152050, hi := -90615171572927160730187254152049 }
def xinvC_196 : Interval := { lo := 175951408744213964673513423448671, hi := 175951408744213964673513623448672 }
theorem p1C_ok_196 : checkIntervalSub p1C_196 (psiAtOneInt ⟨196, by decide⟩) = true := by decide +kernel
theorem d1C_ok_196 : checkIntervalSub d1C_196 (psiDerivAtOneInt ⟨196, by decide⟩) = true := by decide +kernel
theorem d50C_ok_196 : checkIntervalSub d50C_196 (psiDerivAt1_50Int ⟨196, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_196 : checkIntervalSub gm3C_196 (gMin3Int ⟨196, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_196 : checkIntervalSub xinvC_196 (xInvSqrtTwoPiList.getD 196 (ofInt 0)) = true := by decide +kernel

def p1C_197 : Interval := { lo := 267877132680383174540880542837876, hi := 267877132680383174540880742837877 }
def d1C_197 : Interval := { lo := 175145611127285845891355887048429, hi := 175145611127285845891356087048430 }
def d50C_197 : Interval := { lo := 369352935259918333196887868735279, hi := 369352935259918333196888068735280 }
def gm3C_197 : Interval := { lo := -90975494047710690208115295670971, hi := -90975494047710690208115095670970 }
def xinvC_197 : Interval := { lo := 179524026180644705072975626970471, hi := 179524026180644705072975826970472 }
theorem p1C_ok_197 : checkIntervalSub p1C_197 (psiAtOneInt ⟨197, by decide⟩) = true := by decide +kernel
theorem d1C_ok_197 : checkIntervalSub d1C_197 (psiDerivAtOneInt ⟨197, by decide⟩) = true := by decide +kernel
theorem d50C_ok_197 : checkIntervalSub d50C_197 (psiDerivAt1_50Int ⟨197, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_197 : checkIntervalSub gm3C_197 (gMin3Int ⟨197, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_197 : checkIntervalSub xinvC_197 (xInvSqrtTwoPiList.getD 197 (ofInt 0)) = true := by decide +kernel

def p1C_198 : Interval := { lo := 275066161030848711178561968752228, hi := 275066161030848711178562168752229 }
def d1C_198 : Interval := { lo := 178914063619619658270527284559047, hi := 178914063619619658270527484559048 }
def d50C_198 : Interval := { lo := 395911216311377376593649977678652, hi := 395911216311377376593650177678653 }
def gm3C_198 : Interval := { lo := -91325794854016617565300426554310, hi := -91325794854016617565300226554309 }
def xinvC_198 : Interval := { lo := 183206570307427160561652052139096, hi := 183206570307427160561652252139097 }
theorem p1C_ok_198 : checkIntervalSub p1C_198 (psiAtOneInt ⟨198, by decide⟩) = true := by decide +kernel
theorem d1C_ok_198 : checkIntervalSub d1C_198 (psiDerivAtOneInt ⟨198, by decide⟩) = true := by decide +kernel
theorem d50C_ok_198 : checkIntervalSub d50C_198 (psiDerivAt1_50Int ⟨198, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_198 : checkIntervalSub gm3C_198 (gMin3Int ⟨198, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_198 : checkIntervalSub xinvC_198 (xInvSqrtTwoPiList.getD 198 (ofInt 0)) = true := by decide +kernel

def p1C_199 : Interval := { lo := 282487024952161639668068904362996, hi := 282487024952161639668069104362997 }
def d1C_199 : Interval := { lo := 182796861260340769481582558818859, hi := 182796861260340769481582758818860 }
def d50C_199 : Interval := { lo := 423843705858055256668376767520307, hi := 423843705858055256668376967520308 }
def gm3C_199 : Interval := { lo := -91666277681884720463238663059500, hi := -91666277681884720463238463059499 }
def xinvC_199 : Interval := { lo := 187004193938171567784349615594241, hi := 187004193938171567784349815594242 }
theorem p1C_ok_199 : checkIntervalSub p1C_199 (psiAtOneInt ⟨199, by decide⟩) = true := by decide +kernel
theorem d1C_ok_199 : checkIntervalSub d1C_199 (psiDerivAtOneInt ⟨199, by decide⟩) = true := by decide +kernel
theorem d50C_ok_199 : checkIntervalSub d50C_199 (psiDerivAt1_50Int ⟨199, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_199 : checkIntervalSub gm3C_199 (gMin3Int ⟨199, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_199 : checkIntervalSub xinvC_199 (xInvSqrtTwoPiList.getD 199 (ofInt 0)) = true := by decide +kernel

def p1C_200 : Interval := { lo := 290150662243290910971402084309282, hi := 290150662243290910971402284309283 }
def d1C_200 : Interval := { lo := 186799490778456069888341774607354, hi := 186799490778456069888341974607355 }
def d50C_200 : Interval := { lo := 453194460318544346439220221882454, hi := 453194460318544346439220421882455 }
def gm3C_200 : Interval := { lo := -91997142653092206821283059576175, hi := -91997142653092206821282859576174 }
def xinvC_200 : Interval := { lo := 190922377049257067299831228682882, hi := 190922377049257067299831428682883 }
theorem p1C_ok_200 : checkIntervalSub p1C_200 (psiAtOneInt ⟨200, by decide⟩) = true := by decide +kernel
theorem d1C_ok_200 : checkIntervalSub d1C_200 (psiDerivAtOneInt ⟨200, by decide⟩) = true := by decide +kernel
theorem d50C_ok_200 : checkIntervalSub d50C_200 (psiDerivAt1_50Int ⟨200, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_200 : checkIntervalSub gm3C_200 (gMin3Int ⟨200, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_200 : checkIntervalSub xinvC_200 (xInvSqrtTwoPiList.getD 200 (ofInt 0)) = true := by decide +kernel

def p1C_201 : Interval := { lo := 298068718150297616067213560084543, hi := 298068718150297616067213760084544 }
def d1C_201 : Interval := { lo := 190927792437777202702870673329478, hi := 190927792437777202702870873329479 }
def d50C_201 : Interval := { lo := 484008872791147108932519949330298, hi := 484008872791147108932520149330299 }
def gm3C_201 : Interval := { lo := -92318586348901813864907991307443, hi := -92318586348901813864907791307442 }
def xinvC_201 : Interval := { lo := 194966953163925970025489668000189, hi := 194966953163925970025489868000190 }
theorem p1C_ok_201 : checkIntervalSub p1C_201 (psiAtOneInt ⟨201, by decide⟩) = true := by decide +kernel
theorem d1C_ok_201 : checkIntervalSub d1C_201 (psiDerivAtOneInt ⟨201, by decide⟩) = true := by decide +kernel
theorem d50C_ok_201 : checkIntervalSub d50C_201 (psiDerivAt1_50Int ⟨201, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_201 : checkIntervalSub gm3C_201 (gMin3Int ⟨201, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_201 : checkIntervalSub xinvC_201 (xInvSqrtTwoPiList.getD 201 (ofInt 0)) = true := by decide +kernel

def p1C_202 : Interval := { lo := 306253603318797576253809826935999, hi := 306253603318797576253810026936000 }
def d1C_202 : Interval := { lo := 195187989012857836025339420491682, hi := 195187989012857836025339620491683 }
def d50C_202 : Interval := { lo := 516333879714018127631133908369331, hi := 516333879714018127631134108369332 }
def gm3C_202 : Interval := { lo := -92630801840216472062825884901845, hi := -92630801840216472062825684901844 }
def xinvC_202 : Interval := { lo := 199144138331534836774940187295113, hi := 199144138331534836774940387295114 }
theorem p1C_ok_202 : checkIntervalSub p1C_202 (psiAtOneInt ⟨202, by decide⟩) = true := by decide +kernel
theorem d1C_ok_202 : checkIntervalSub d1C_202 (psiDerivAtOneInt ⟨202, by decide⟩) = true := by decide +kernel
theorem d50C_ok_202 : checkIntervalSub d50C_202 (psiDerivAt1_50Int ⟨202, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_202 : checkIntervalSub gm3C_202 (gMin3Int ⟨202, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_202 : checkIntervalSub xinvC_202 (xInvSqrtTwoPiList.getD 202 (ofInt 0)) = true := by decide +kernel

def p1C_203 : Interval := { lo := 314718557542362300143704938648279, hi := 314718557542362300143705138648280 }
def d1C_203 : Interval := { lo := 199586717663065113899164348650211, hi := 199586717663065113899164548650212 }
def d50C_203 : Interval := { lo := 550218192938499205383254423017892, hi := 550218192938499205383254623017893 }
def gm3C_203 : Interval := { lo := -92933978719910077526827307427180, hi := -92933978719910077526827107427179 }
def xinvC_203 : Interval := { lo := 203460563004730665749372390566534, hi := 203460563004730665749372590566535 }
theorem p1C_ok_203 : checkIntervalSub p1C_203 (psiAtOneInt ⟨203, by decide⟩) = true := by decide +kernel
theorem d1C_ok_203 : checkIntervalSub d1C_203 (psiDerivAtOneInt ⟨203, by decide⟩) = true := by decide +kernel
theorem d50C_ok_203 : checkIntervalSub d50C_203 (psiDerivAt1_50Int ⟨203, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_203 : checkIntervalSub gm3C_203 (gMin3Int ⟨203, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_203 : checkIntervalSub xinvC_203 (xInvSqrtTwoPiList.getD 203 (ofInt 0)) = true := by decide +kernel

def p1C_204 : Interval := { lo := 323477719994501761331276636535052, hi := 323477719994501761331276836535053 }
def d1C_204 : Interval := { lo := 204131065048596269748378100814666, hi := 204131065048596269748378300814667 }
def d50C_204 : Interval := { lo := 585712559417946464965692794485891, hi := 585712559417946464965692994485892 }
def gm3C_204 : Interval := { lo := -93228303137119184238034197658062, hi := -93228303137119184238033997658061 }
def xinvC_204 : Interval := { lo := 207923307158373810960226024457326, hi := 207923307158373810960226224457327 }
theorem p1C_ok_204 : checkIntervalSub p1C_204 (psiAtOneInt ⟨204, by decide⟩) = true := by decide +kernel
theorem d1C_ok_204 : checkIntervalSub d1C_204 (psiDerivAtOneInt ⟨204, by decide⟩) = true := by decide +kernel
theorem d50C_ok_204 : checkIntervalSub d50C_204 (psiDerivAt1_50Int ⟨204, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_204 : checkIntervalSub gm3C_204 (gMin3Int ⟨204, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_204 : checkIntervalSub xinvC_204 (xInvSqrtTwoPiList.getD 204 (ofInt 0)) = true := by decide +kernel

def p1C_205 : Interval := { lo := 332546206726719664790820545520343, hi := 332546206726719664790820745520344 }
def d1C_205 : Interval := { lo := 208828606079675574890196832946126, hi := 208828606079675574890197032946127 }
def d50C_205 : Interval := { lo := 622870051029353360748294573051137, hi := 622870051029353360748294773051138 }
def gm3C_205 : Interval := { lo := -93513957833294790763244763422317, hi := -93513957833294790763244563422316 }
def xinvC_205 : Interval := { lo := 212539939041452926695591852620213, hi := 212539939041452926695592052620214 }
theorem p1C_ok_205 : checkIntervalSub p1C_205 (psiAtOneInt ⟨205, by decide⟩) = true := by decide +kernel
theorem d1C_ok_205 : checkIntervalSub d1C_205 (psiDerivAtOneInt ⟨205, by decide⟩) = true := by decide +kernel
theorem d50C_ok_205 : checkIntervalSub d50C_205 (psiDerivAt1_50Int ⟨205, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_205 : checkIntervalSub gm3C_205 (gMin3Int ⟨205, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_205 : checkIntervalSub xinvC_205 (xInvSqrtTwoPiList.getD 205 (ofInt 0)) = true := by decide +kernel

def p1C_206 : Interval := { lo := 341940196324954991043329981420128, hi := 341940196324954991043330181420129 }
def d1C_206 : Interval := { lo := 213687446745078907566123133390787, hi := 213687446745078907566123333390788 }
def d50C_206 : Interval := { lo := 661746387416412381675262163799001, hi := 661746387416412381675262363799002 }
def gm3C_206 : Interval := { lo := -93791122179826904973580382418317, hi := -93791122179826904973580182418316 }
def xinvC_206 : Interval := { lo := 217318558008148853509391569490571, hi := 217318558008148853509391769490572 }
theorem p1C_ok_206 : checkIntervalSub p1C_206 (psiAtOneInt ⟨206, by decide⟩) = true := by decide +kernel
theorem d1C_ok_206 : checkIntervalSub d1C_206 (psiDerivAtOneInt ⟨206, by decide⟩) = true := by decide +kernel
theorem d50C_ok_206 : checkIntervalSub d50C_206 (psiDerivAt1_50Int ⟨206, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_206 : checkIntervalSub gm3C_206 (gMin3Int ⟨206, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_206 : checkIntervalSub xinvC_206 (xInvSqrtTwoPiList.getD 206 (ofInt 0)) = true := by decide +kernel

def p1C_207 : Interval := { lo := 351677024744196901554248400780596, hi := 351677024744196901554248600780597 }
def d1C_207 : Interval := { lo := 218716271529870398888290758357611, hi := 218716271529870398888290958357612 }
def d50C_207 : Interval := { lo := 702400295179688724211917822324118, hi := 702400295179688724211918022324119 }
def gm3C_207 : Interval := { lo := -94059972217067272184317652812294, hi := -94059972217067272184317452812293 }
def xinvC_207 : Interval := { lo := 222267841937941063423684133392012, hi := 222267841937941063423684333392013 }
theorem p1C_ok_207 : checkIntervalSub p1C_207 (psiAtOneInt ⟨207, by decide⟩) = true := by decide +kernel
theorem d1C_ok_207 : checkIntervalSub d1C_207 (psiDerivAtOneInt ⟨207, by decide⟩) = true := by decide +kernel
theorem d50C_ok_207 : checkIntervalSub d50C_207 (psiDerivAt1_50Int ⟨207, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_207 : checkIntervalSub gm3C_207 (gMin3Int ⟨207, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_207 : checkIntervalSub xinvC_207 (xInvSqrtTwoPiList.getD 207 (ofInt 0)) = true := by decide +kernel

def p1C_208 : Interval := { lo := 361775290489392676716823306393515, hi := 361775290489392676716823506393516 }
def d1C_208 : Interval := { lo := 223924396006402402703865486735285, hi := 223924396006402402703865686735286 }
def d50C_208 : Interval := { lo := 744893907253521612366590707994619, hi := 744893907253521612366590907994620 }
def gm3C_208 : Interval := { lo := -94320680694587592183782808793915, hi := -94320680694587592183782608793914 }
def xinvC_208 : Interval := { lo := 227397099828816626425769154162597, hi := 227397099828816626425769354162598 }
theorem p1C_ok_208 : checkIntervalSub p1C_208 (psiAtOneInt ⟨208, by decide⟩) = true := by decide +kernel
theorem d1C_ok_208 : checkIntervalSub d1C_208 (psiDerivAtOneInt ⟨208, by decide⟩) = true := by decide +kernel
theorem d50C_ok_208 : checkIntervalSub d50C_208 (psiDerivAt1_50Int ⟨208, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_208 : checkIntervalSub gm3C_208 (gMin3Int ⟨208, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_208 : checkIntervalSub xinvC_208 (xInvSqrtTwoPiList.getD 208 (ofInt 0)) = true := by decide +kernel

def p1C_209 : Interval := { lo := 372254971483823068968619636779753, hi := 372254971483823068968619836779754 }
def d1C_209 : Interval := { lo := 229321825269157862922434486417152, hi := 229321825269157862922434686417153 }
def d50C_209 : Interval := { lo := 789293206913630799778550690411214, hi := 789293206913630799778550890411215 }
def gm3C_209 : Interval := { lo := -94573417112521771571358889253990, hi := -94573417112521771571358689253989 }
def xinvC_209 : Interval := { lo := 232716330234169062131635101628389, hi := 232716330234169062131635301628390 }
theorem p1C_ok_209 : checkIntervalSub p1C_209 (psiAtOneInt ⟨209, by decide⟩) = true := by decide +kernel
theorem d1C_ok_209 : checkIntervalSub d1C_209 (psiDerivAtOneInt ⟨209, by decide⟩) = true := by decide +kernel
theorem d50C_ok_209 : checkIntervalSub d50C_209 (psiDerivAt1_50Int ⟨209, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_209 : checkIntervalSub gm3C_209 (gMin3Int ⟨209, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_209 : checkIntervalSub xinvC_209 (xInvSqrtTwoPiList.getD 209 (ofInt 0)) = true := by decide +kernel

def p1C_210 : Interval := { lo := 383137555168560837476769670847326, hi := 383137555168560837476769870847327 }
def d1C_210 : Interval := { lo := 234919318985235290327285233457354, hi := 234919318985235290327285433457355 }
def d50C_210 : Interval := { lo := 835668521570509605963843411730397, hi := 835668521570509605963843611730398 }
def gm3C_210 : Interval := { lo := -94818347763851300217944766940478, hi := -94818347763851300217944566940477 }
def xinvC_210 : Interval := { lo := 238236286315195174656590330130626, hi := 238236286315195174656590530130627 }
theorem p1C_ok_210 : checkIntervalSub p1C_210 (psiAtOneInt ⟨210, by decide⟩) = true := by decide +kernel
theorem d1C_ok_210 : checkIntervalSub d1C_210 (psiDerivAtOneInt ⟨210, by decide⟩) = true := by decide +kernel
theorem d50C_ok_210 : checkIntervalSub d50C_210 (psiDerivAt1_50Int ⟨210, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_210 : checkIntervalSub gm3C_210 (gMin3Int ⟨210, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_210 : checkIntervalSub xinvC_210 (xInvSqrtTwoPiList.getD 210 (ofInt 0)) = true := by decide +kernel

def p1C_211 : Interval := { lo := 394446183614107568563339051431796, hi := 394446183614107568563339251431797 }
def d1C_211 : Interval := { lo := 240728463951016653114527526232306, hi := 240728463951016653114527726232307 }
def d50C_211 : Interval := { lo := 884095072341327314814590373515312, hi := 884095072341327314814590573515313 }
def gm3C_211 : Interval := { lo := -95055635777502742909977661564391, hi := -95055635777502742909977461564390 }
def xinvC_211 : Interval := { lo := 243968548399337676124813067421410, hi := 243968548399337676124813267421411 }
theorem p1C_ok_211 : checkIntervalSub p1C_211 (psiAtOneInt ⟨211, by decide⟩) = true := by decide +kernel
theorem d1C_ok_211 : checkIntervalSub d1C_211 (psiDerivAtOneInt ⟨211, by decide⟩) = true := by decide +kernel
theorem d50C_ok_211 : checkIntervalSub d50C_211 (psiDerivAt1_50Int ⟨211, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_211 : checkIntervalSub gm3C_211 (gMin3Int ⟨211, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_211 : checkIntervalSub xinvC_211 (xInvSqrtTwoPiList.getD 211 (ofInt 0)) = true := by decide +kernel

def p1C_212 : Interval := { lo := 406205815704691362704491757566860, hi := 406205815704691362704491957566861 }
def d1C_212 : Interval := { lo := 246761755185252625089584573162926, hi := 246761755185252625089584773162927 }
def d50C_212 : Interval := { lo := 934653586381336536642550532381908, hi := 934653586381336536642550732381909 }
def gm3C_212 : Interval := { lo := -95285441162135635725206969426476, hi := -95285441162135635725206769426475 }
def xinvC_212 : Interval := { lo := 249925605075015177650613166958892, hi := 249925605075015177650613366958893 }
theorem p1C_ok_212 : checkIntervalSub p1C_212 (psiAtOneInt ⟨212, by decide⟩) = true := by decide +kernel
theorem d1C_ok_212 : checkIntervalSub d1C_212 (psiDerivAtOneInt ⟨212, by decide⟩) = true := by decide +kernel
theorem d50C_ok_212 : checkIntervalSub d50C_212 (psiDerivAt1_50Int ⟨212, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_212 : checkIntervalSub gm3C_212 (gMin3Int ⟨212, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_212 : checkIntervalSub xinvC_212 (xInvSqrtTwoPiList.getD 212 (ofInt 0)) = true := by decide +kernel

def p1C_213 : Interval := { lo := 418443408785385210462893704424228, hi := 418443408785385210462893904424229 }
def d1C_213 : Interval := { lo := 253032686753638636685190383907397, hi := 253032686753638636685190583907398 }
def d50C_213 : Interval := { lo := 987430980124114657077393578615194, hi := 987430980124114657077393778615195 }
def gm3C_213 : Interval := { lo := -95507920850507805864518736297714, hi := -95507920850507805864518536297713 }
def xinvC_213 : Interval := { lo := 256120944017719779237445270477873, hi := 256120944017719779237445470477874 }
theorem p1C_ok_213 : checkIntervalSub p1C_213 (psiAtOneInt ⟨213, by decide⟩) = true := by decide +kernel
theorem d1C_ok_213 : checkIntervalSub d1C_213 (psiDerivAtOneInt ⟨213, by decide⟩) = true := by decide +kernel
theorem d50C_ok_213 : checkIntervalSub d50C_213 (psiDerivAt1_50Int ⟨213, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_213 : checkIntervalSub gm3C_213 (gMin3Int ⟨213, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_213 : checkIntervalSub xinvC_213 (xInvSqrtTwoPiList.getD 213 (ofInt 0)) = true := by decide +kernel

def p1C_214 : Interval := { lo := 431188122552436101669228403319338, hi := 431188122552436101669228603319339 }
def d1C_214 : Interval := { lo := 259555853715070645594972702641861, hi := 259555853715070645594972902641862 }
def d50C_214 : Interval := { lo := 1042521122964440000132952067674542, hi := 1042521122964440000132952267674543 }
def gm3C_214 : Interval := { lo := -95723228744313326134625320860936, hi := -95723228744313326134625120860935 }
def xinvC_214 : Interval := { lo := 262569153937677629868637868018037, hi := 262569153937677629868638068018038 }
theorem p1C_ok_214 : checkIntervalSub p1C_214 (psiAtOneInt ⟨214, by decide⟩) = true := by decide +kernel
theorem d1C_ok_214 : checkIntervalSub d1C_214 (psiDerivAtOneInt ⟨214, by decide⟩) = true := by decide +kernel
theorem d50C_ok_214 : checkIntervalSub d50C_214 (psiDerivAt1_50Int ⟨214, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_214 : checkIntervalSub gm3C_214 (gMin3Int ⟨214, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_214 : checkIntervalSub xinvC_214 (xInvSqrtTwoPiList.getD 214 (ofInt 0)) = true := by decide +kernel

def p1C_215 : Interval := { lo := 444471548430593317151730399208860, hi := 444471548430593317151730599208861 }
def d1C_215 : Interval := { lo := 266347066811469088149825354842874, hi := 266347066811469088149825554842875 }
def d50C_215 : Interval := { lo := 1100025692562603916061137925257692, hi := 1100025692562603916061138125257693 }
def gm3C_215 : Interval := { lo := -95931515759396001890218533254789, hi := -95931515759396001890218333254788 }
def xinvC_215 : Interval := { lo := 269286039270967057609463490455707, hi := 269286039270967057609463690455708 }
theorem p1C_ok_215 : checkIntervalSub p1C_215 (psiAtOneInt ⟨215, by decide⟩) = true := by decide +kernel
theorem d1C_ok_215 : checkIntervalSub d1C_215 (psiDerivAtOneInt ⟨215, by decide⟩) = true := by decide +kernel
theorem d50C_ok_215 : checkIntervalSub d50C_215 (psiDerivAt1_50Int ⟨215, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_215 : checkIntervalSub gm3C_215 (gMin3Int ⟨215, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_215 : checkIntervalSub xinvC_215 (xInvSqrtTwoPiList.getD 215 (ofInt 0)) = true := by decide +kernel

def p1C_216 : Interval := { lo := 458327968233358637264641762574317, hi := 458327968233358637264641962574318 }
def d1C_216 : Interval := { lo := 273423481799126939031340884242042, hi := 273423481799126939031341084242043 }
def d50C_216 : Interval := { lo := 1160055134909320396402385045387039, hi := 1160055134909320396402385245387040 }
def gm3C_216 : Interval := { lo := -96132929871248498178499235484899, hi := -96132929871248498178499035484898 }
def xinvC_216 : Interval := { lo := 276288749512056035466919990443917, hi := 276288749512056035466920190443918 }
theorem p1C_ok_216 : checkIntervalSub p1C_216 (psiAtOneInt ⟨216, by decide⟩) = true := by decide +kernel
theorem d1C_ok_216 : checkIntervalSub d1C_216 (psiDerivAtOneInt ⟨216, by decide⟩) = true := by decide +kernel
theorem d50C_ok_216 : checkIntervalSub d50C_216 (psiDerivAt1_50Int ⟨216, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_216 : checkIntervalSub gm3C_216 (gMin3Int ⟨216, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_216 : checkIntervalSub xinvC_216 (xInvSqrtTwoPiList.getD 216 (ofInt 0)) = true := by decide +kernel

def p1C_217 : Interval := { lo := 472794646562241773584407233562974, hi := 472794646562241773584407433562975 }
def d1C_217 : Interval := { lo := 280803745649618400027690825459150, hi := 280803745649618400027691025459151 }
def d50C_217 : Interval := { lo := 1222729744634110836293326528199087, hi := 1222729744634110836293326728199088 }
def gm3C_217 : Interval := { lo := -96327616160713975671385551448241, hi := -96327616160713975671385351448240 }
def xinvC_217 : Interval := { lo := 283595925415801055839918077388136, hi := 283595925415801055839918277388137 }
theorem p1C_ok_217 : checkIntervalSub p1C_217 (psiAtOneInt ⟨217, by decide⟩) = true := by decide +kernel
theorem d1C_ok_217 : checkIntervalSub d1C_217 (psiDerivAtOneInt ⟨217, by decide⟩) = true := by decide +kernel
theorem d50C_ok_217 : checkIntervalSub d50C_217 (psiDerivAt1_50Int ⟨217, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_217 : checkIntervalSub gm3C_217 (gMin3Int ⟨217, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_217 : checkIntervalSub xinvC_217 (xInvSqrtTwoPiList.getD 217 (ofInt 0)) = true := by decide +kernel

def p1C_218 : Interval := { lo := 487912162193297029604349403342351, hi := 487912162193297029604349603342352 }
def d1C_218 : Interval := { lo := 288508162244401379247533969034305, hi := 288508162244401379247534169034306 }
def d50C_218 : Interval := { lo := 1288180883851785934450568568625706, hi := 1288180883851785934450568768625707 }
def gm3C_218 : Interval := { lo := -96515716859813441797823761906564, hi := -96515716859813441797823561906563 }
def xinvC_218 : Interval := { lo := 291227864693045854896160523752098, hi := 291227864693045854896160723752099 }
theorem p1C_ok_218 : checkIntervalSub p1C_218 (psiAtOneInt ⟨218, by decide⟩) = true := by decide +kernel
theorem d1C_ok_218 : checkIntervalSub d1C_218 (psiDerivAtOneInt ⟨218, by decide⟩) = true := by decide +kernel
theorem d50C_ok_218 : checkIntervalSub d50C_218 (psiDerivAt1_50Int ⟨218, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_218 : checkIntervalSub gm3C_218 (gMin3Int ⟨218, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_218 : checkIntervalSub xinvC_218 (xInvSqrtTwoPiList.getD 218 (ofInt 0)) = true := by decide +kernel

def p1C_219 : Interval := { lo := 503724784653449323392836556285069, hi := 503724784653449323392836756285070 }
def d1C_219 : Interval := { lo := 296558880664363261503466763320322, hi := 296558880664363261503466963320323 }
def d50C_219 : Interval := { lo := 1356552361227317584874039091402362, hi := 1356552361227317584874039291402363 }
def gm3C_219 : Interval := { lo := -96697371397627962942030064954021, hi := -96697371397627962942029864954020 }
def xinvC_219 : Interval := { lo := 299206710301074508454959444950786, hi := 299206710301074508454959644950787 }
theorem p1C_ok_219 : checkIntervalSub p1C_219 (psiAtOneInt ⟨219, by decide⟩) = true := by decide +kernel
theorem d1C_ok_219 : checkIntervalSub d1C_219 (psiDerivAtOneInt ⟨219, by decide⟩) = true := by decide +kernel
theorem d50C_ok_219 : checkIntervalSub d50C_219 (psiDerivAt1_50Int ⟨219, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_219 : checkIntervalSub gm3C_219 (gMin3Int ⟨219, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_219 : checkIntervalSub xinvC_219 (xInvSqrtTwoPiList.getD 219 (ofInt 0)) = true := by decide +kernel

def p1C_220 : Interval := { lo := 520280903343072846546278399922967, hi := 520280903343072846546278599922968 }
def d1C_220 : Interval := { lo := 304980109752537302519174331050930, hi := 304980109752537302519174531050931 }
def d50C_220 : Interval := { lo := 1428001997032037350809302287516869, hi := 1428001997032037350809302487516870 }
def gm3C_220 : Interval := { lo := -96872716446170447932349274919984, hi := -96872716446170447932349074919983 }
def xinvC_220 : Interval := { lo := 307556665007151006365330408995924, hi := 307556665007151006365330608995925 }
theorem p1C_ok_220 : checkIntervalSub p1C_220 (psiAtOneInt ⟨220, by decide⟩) = true := by decide +kernel
theorem d1C_ok_220 : checkIntervalSub d1C_220 (psiDerivAtOneInt ⟨220, by decide⟩) = true := by decide +kernel
theorem d50C_ok_220 : checkIntervalSub d50C_220 (psiDerivAt1_50Int ⟨220, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_220 : checkIntervalSub gm3C_220 (gMin3Int ⟨220, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_220 : checkIntervalSub xinvC_220 (xInvSqrtTwoPiList.getD 220 (ofInt 0)) = true := by decide +kernel

def p1C_221 : Interval := { lo := 537633517962516886788306669860334, hi := 537633517962516886788306869860335 }
def d1C_221 : Interval := { lo := 313798363328832853656357085832409, hi := 313798363328832853656357285832410 }
def d50C_221 : Interval := { lo := 1502703404931664706700269352662233, hi := 1502703404931664706700269552662234 }
def gm3C_221 : Interval := { lo := -97041885966186924296237118110092, hi := -97041885966186924296236918110091 }
def xinvC_221 : Interval := { lo := 316304236603993051795242847519402, hi := 316304236603993051795243047519403 }
theorem p1C_ok_221 : checkIntervalSub p1C_221 (psiAtOneInt ⟨221, by decide⟩) = true := by decide +kernel
theorem d1C_ok_221 : checkIntervalSub d1C_221 (psiDerivAtOneInt ⟨221, by decide⟩) = true := by decide +kernel
theorem d50C_ok_221 : checkIntervalSub d50C_221 (psiDerivAt1_50Int ⟨221, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_221 : checkIntervalSub gm3C_221 (gMin3Int ⟨221, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_221 : checkIntervalSub xinvC_221 (xInvSqrtTwoPiList.getD 221 (ofInt 0)) = true := by decide +kernel

def p1C_222 : Interval := { lo := 555840800709091951842582040436402, hi := 555840800709091951842582240436403 }
def d1C_222 : Interval := { lo := 323042741290032163504153183311387, hi := 323042741290032163504153383311388 }
def d50C_222 : Interval := { lo := 1580848027302225047175846440950048, hi := 1580848027302225047175846640950049 }
def gm3C_222 : Interval := { lo := -97205011252832107660244636275284, hi := -97205011252832107660244436275283 }
def xinvC_222 : Interval := { lo := 325478519010437148221736380605001, hi := 325478519010437148221736580605002 }
theorem p1C_ok_222 : checkIntervalSub p1C_222 (psiAtOneInt ⟨222, by decide⟩) = true := by decide +kernel
theorem d1C_ok_222 : checkIntervalSub d1C_222 (psiDerivAtOneInt ⟨222, by decide⟩) = true := by decide +kernel
theorem d50C_ok_222 : checkIntervalSub d50C_222 (psiDerivAt1_50Int ⟨222, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_222 : checkIntervalSub gm3C_222 (gMin3Int ⟨222, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_222 : checkIntervalSub xinvC_222 (xInvSqrtTwoPiList.getD 222 (ofInt 0)) = true := by decide +kernel

def p1C_223 : Interval := { lo := 574966742804332137969718813381001, hi := 574966742804332137969719013381002 }
def d1C_223 : Interval := { lo := 332745252874958127709245940341529, hi := 332745252874958127709246140341530 }
def d50C_223 : Interval := { lo := 1662647468285181943695781778136440, hi := 1662647468285181943695781978136441 }
def gm3C_223 : Interval := { lo := -97362220981168630828299085599036, hi := -97362220981168630828298885599035 }
def xinvC_223 : Interval := { lo := 335111515537203449469554590344880, hi := 335111515537203449469554790344881 }
theorem p1C_ok_223 : checkIntervalSub p1C_223 (psiAtOneInt ⟨223, by decide⟩) = true := by decide +kernel
theorem d1C_ok_223 : checkIntervalSub d1C_223 (psiDerivAtOneInt ⟨223, by decide⟩) = true := by decide +kernel
theorem d50C_ok_223 : checkIntervalSub d50C_223 (psiDerivAt1_50Int ⟨223, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_223 : checkIntervalSub gm3C_223 (gMin3Int ⟨223, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_223 : checkIntervalSub xinvC_223 (xInvSqrtTwoPiList.getD 223 (ofInt 0)) = true := by decide +kernel

def p1C_224 : Interval := { lo := 595081900487722377932471797266264, hi := 595081900487722377932471997266265 }
def d1C_224 : Interval := { lo := 342941189662903914545718330472105, hi := 342941189662903914545718530472106 }
def d50C_224 : Interval := { lo := 1748336177916491010255112227099505, hi := 1748336177916491010255112427099506 }
def gm3C_224 : Interval := { lo := -97513641251443570974403526322445, hi := -97513641251443570974403326322444 }
def xinvC_224 : Interval := { lo := 345238511885855202063414759558599, hi := 345238511885855202063414959558600 }
theorem p1C_ok_224 : checkIntervalSub p1C_224 (psiAtOneInt ⟨224, by decide⟩) = true := by decide +kernel
theorem d1C_ok_224 : checkIntervalSub d1C_224 (psiDerivAtOneInt ⟨224, by decide⟩) = true := by decide +kernel
theorem d50C_ok_224 : checkIntervalSub d50C_224 (psiDerivAt1_50Int ⟨224, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_224 : checkIntervalSub gm3C_224 (gMin3Int ⟨224, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_224 : checkIntervalSub xinvC_224 (xInvSqrtTwoPiList.getD 224 (ofInt 0)) = true := by decide +kernel

def p1C_225 : Interval := { lo := 616264258799645433272105639130516, hi := 616264258799645433272105839130517 }
def d1C_225 : Interval := { lo := 353669557466698708099804352720710, hi := 353669557466698708099804552720711 }
def d50C_225 : Interval := { lo := 1838174551945103547471560782358889, hi := 1838174551945103547471560982358890 }
def gm3C_225 : Interval := { lo := -97659395634099908491549367636437, hi := -97659395634099908491549167636436 }
def xinvC_225 : Interval := { lo := 355898508042330731109583358730935, hi := 355898508042330731109583558730936 }
theorem p1C_ok_225 : checkIntervalSub p1C_225 (psiAtOneInt ⟨225, by decide⟩) = true := by decide +kernel
theorem d1C_ok_225 : checkIntervalSub d1C_225 (psiDerivAtOneInt ⟨225, by decide⟩) = true := by decide +kernel
theorem d50C_ok_225 : checkIntervalSub d50C_225 (psiDerivAt1_50Int ⟨225, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_225 : checkIntervalSub gm3C_225 (gMin3Int ⟨225, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_225 : checkIntervalSub xinvC_225 (xInvSqrtTwoPiList.getD 225 (ofInt 0)) = true := by decide +kernel

def p1C_226 : Interval := { lo := 638600235437980436353630299424790, hi := 638600235437980436353630499424791 }
def d1C_226 : Interval := { lo := 364973578262622470003355436860420, hi := 364973578262622470003355636860421 }
def d50C_226 : Interval := { lo := 1932452525977658605778517004578292, hi := 1932452525977658605778517204578293 }
def gm3C_226 : Interval := { lo := -97799605214484285814134595851717, hi := -97799605214484285814134395851716 }
def xinvC_226 : Interval := { lo := 367134720207264396860950260561235, hi := 367134720207264396860950460561236 }
theorem p1C_ok_226 : checkIntervalSub p1C_226 (psiAtOneInt ⟨226, by decide⟩) = true := by decide +kernel
theorem d1C_ok_226 : checkIntervalSub d1C_226 (psiDerivAtOneInt ⟨226, by decide⟩) = true := by decide +kernel
theorem d50C_ok_226 : checkIntervalSub d50C_226 (psiDerivAt1_50Int ⟨226, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_226 : checkIntervalSub gm3C_226 (gMin3Int ⟨226, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_226 : checkIntervalSub xinvC_226 (xInvSqrtTwoPiList.getD 226 (ofInt 0)) = true := by decide +kernel

def p1C_227 : Interval := { lo := 662185851924880968475584539671593, hi := 662185851924880968475584739671594 }
def d1C_227 : Interval := { lo := 376901275775430889837549814893881, hi := 376901275775430889837550014893882 }
def d50C_227 : Interval := { lo := 2031493760108826207632423048969825, hi := 2031493760108826207632423248969826 }
def gm3C_227 : Interval := { lo := -97934388637215924508900969095568, hi := -97934388637215924508900769095567 }
def xinvC_227 : Interval := { lo := 378995166381361044042948656937662, hi := 378995166381361044042948856937663 }
theorem p1C_ok_227 : checkIntervalSub p1C_227 (psiAtOneInt ⟨227, by decide⟩) = true := by decide +kernel
theorem d1C_ok_227 : checkIntervalSub d1C_227 (psiDerivAtOneInt ⟨227, by decide⟩) = true := by decide +kernel
theorem d50C_ok_227 : checkIntervalSub d50C_227 (psiDerivAt1_50Int ⟨227, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_227 : checkIntervalSub gm3C_227 (gMin3Int ⟨227, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_227 : checkIntervalSub xinvC_227 (xInvSqrtTwoPiList.getD 227 (ofInt 0)) = true := by decide +kernel

def p1C_228 : Interval := { lo := 687128105545753006401330510831034, hi := 687128105545753006401330710831035 }
def d1C_228 : Interval := { lo := 389506161449498036640338404781490, hi := 389506161449498036640338604781491 }
def d50C_228 : Interval := { lo := 2135660532221381739376834285292052, hi := 2135660532221381739376834485292053 }
def gm3C_228 : Interval := { lo := -98063862150184818757483117209397, hi := -98063862150184818757482917209396 }
def xinvC_228 : Interval := { lo := 391533352336834642492489818821314, hi := 391533352336834642492490018821315 }
theorem p1C_ok_228 : checkIntervalSub p1C_228 (psiAtOneInt ⟨228, by decide⟩) = true := by decide +kernel
theorem d1C_ok_228 : checkIntervalSub d1C_228 (psiDerivAtOneInt ⟨228, by decide⟩) = true := by decide +kernel
theorem d50C_ok_228 : checkIntervalSub d50C_228 (psiDerivAt1_50Int ⟨228, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_228 : checkIntervalSub gm3C_228 (gMin3Int ⟨228, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_228 : checkIntervalSub xinvC_228 (xInvSqrtTwoPiList.getD 228 (ofInt 0)) = true := by decide +kernel

def p1C_229 : Interval := { lo := 713546583395869864056344410693930, hi := 713546583395869864056344610693931 }
def d1C_229 : Interval := { lo := 402848041473792781427746022264797, hi := 402848041473792781427746222264798 }
def d50C_229 : Interval := { lo := 2245359485990675805049568710014554, hi := 2245359485990675805049568910014555 }
def gm3C_229 : Interval := { lo := -98188139648150366843859109268538, hi := -98188139648150366843858909268537 }
def xinvC_229 : Interval := { lo := 404809078642630217321415754933416, hi := 404809078642630217321415954933417 }
theorem p1C_ok_229 : checkIntervalSub p1C_229 (psiAtOneInt ⟨229, by decide⟩) = true := by decide +kernel
theorem d1C_ok_229 : checkIntervalSub d1C_229 (psiDerivAtOneInt ⟨229, by decide⟩) = true := by decide +kernel
theorem d50C_ok_229 : checkIntervalSub d50C_229 (psiDerivAt1_50Int ⟨229, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_229 : checkIntervalSub gm3C_229 (gMin3Int ⟨229, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_229 : checkIntervalSub xinvC_229 (xInvSqrtTwoPiList.getD 229 (ofInt 0)) = true := by decide +kernel

def p1C_230 : Interval := { lo := 741575369890773543051866191301269, hi := 741575369890773543051866391301270 }
def d1C_230 : Interval := { lo := 416993970538761355845465169709667, hi := 416993970538761355845465369709668 }
def d50C_230 : Interval := { lo := 2361048415070185744402494957458273, hi := 2361048415070185744402495157458274 }
def gm3C_230 : Interval := { lo := -98307332715914442433204898357964, hi := -98307332715914442433204698357963 }
def xinvC_230 : Interval := { lo := 418889394421504311836943262931100, hi := 418889394421504311836943462931101 }
theorem p1C_ok_230 : checkIntervalSub p1C_230 (psiAtOneInt ⟨230, by decide⟩) = true := by decide +kernel
theorem d1C_ok_230 : checkIntervalSub d1C_230 (psiDerivAtOneInt ⟨230, by decide⟩) = true := by decide +kernel
theorem d50C_ok_230 : checkIntervalSub d50C_230 (psiDerivAt1_50Int ⟨230, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_230 : checkIntervalSub gm3C_230 (gMin3Int ⟨230, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_230 : checkIntervalSub xinvC_230 (xInvSqrtTwoPiList.getD 230 (ofInt 0)) = true := by decide +kernel

def p1C_231 : Interval := { lo := 771365311935649525848331184973185, hi := 771365311935649525848331384973186 }
def d1C_231 : Interval := { lo := 432019384422707365797883989803566, hi := 432019384422707365797884189803567 }
def d50C_231 : Interval := { lo := 2483244310340681155066464390022287, hi := 2483244310340681155066464590022288 }
def gm3C_231 : Interval := { lo := -98421550671045556558176023030199, hi := -98421550671045556558175823030198 }
def xinvC_231 : Interval := { lo := 433849729936558037259691240178640, hi := 433849729936558037259691440178641 }
theorem p1C_ok_231 : checkIntervalSub p1C_231 (psiAtOneInt ⟨231, by decide⟩) = true := by decide +kernel
theorem d1C_ok_231 : checkIntervalSub d1C_231 (psiDerivAtOneInt ⟨231, by decide⟩) = true := by decide +kernel
theorem d50C_ok_231 : checkIntervalSub d50C_231 (psiDerivAt1_50Int ⟨231, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_231 : checkIntervalSub gm3C_231 (gMin3Int ⟨231, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_231 : checkIntervalSub xinvC_231 (xInvSqrtTwoPiList.getD 231 (ofInt 0)) = true := by decide +kernel

def p1C_232 : Interval := { lo := 803086722515362202363013907036129, hi := 803086722515362202363014107036130 }
def d1C_232 : Interval := { lo := 448009451788510793374940134224208, hi := 448009451788510793374940334224209 }
def d50C_232 : Interval := { lo := 2612532955689439328644562252673452, hi := 2612532955689439328644562452673453 }
def gm3C_232 : Interval := { lo := -98530900606133230881225250575076, hi := -98530900606133230881225050575075 }
def xinvC_232 : Interval := { lo := 449775248388066841741971344990536, hi := 449775248388066841741971544990537 }
theorem p1C_ok_232 : checkIntervalSub p1C_232 (psiAtOneInt ⟨232, by decide⟩) = true := by decide +kernel
theorem d1C_ok_232 : checkIntervalSub d1C_232 (psiDerivAtOneInt ⟨232, by decide⟩) = true := by decide +kernel
theorem d50C_ok_232 : checkIntervalSub d50C_232 (psiDerivAt1_50Int ⟨232, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_232 : checkIntervalSub gm3C_232 (gMin3Int ⟨232, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_232 : checkIntervalSub xinvC_232 (xInvSqrtTwoPiList.getD 232 (ofInt 0)) = true := by decide +kernel

def p1C_233 : Interval := { lo := 836932625003288326300442893399614, hi := 836932625003288326300443093399615 }
def d1C_233 : Interval := { lo := 465060696339752751831984971559605, hi := 465060696339752751831985171559606 }
def d50C_233 : Interval := { lo := 2749580433940721402724698693568972, hi := 2749580433940721402724698893568973 }
def gm3C_233 : Interval := { lo := -98635487430554003876416168944137, hi := -98635487430554003876415968944136 }
def xinvC_233 : Interval := { lo := 466762468069676233189736790123226, hi := 466762468069676233189736990123227 }
theorem p1C_ok_233 : checkIntervalSub p1C_233 (psiAtOneInt ⟨233, by decide⟩) = true := by decide +kernel
theorem d1C_ok_233 : checkIntervalSub d1C_233 (psiDerivAtOneInt ⟨233, by decide⟩) = true := by decide +kernel
theorem d50C_ok_233 : checkIntervalSub d50C_233 (psiDerivAt1_50Int ⟨233, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_233 : checkIntervalSub gm3C_233 (gMin3Int ⟨233, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_233 : checkIntervalSub xinvC_233 (xInvSqrtTwoPiList.getD 233 (ofInt 0)) = true := by decide +kernel

def p1C_234 : Interval := { lo := 873122668707262029627950797039832, hi := 873122668707262029627950997039833 }
def d1C_234 : Interval := { lo := 483282954595400946243578420249168, hi := 483282954595400946243578620249169 }
def d50C_234 : Interval := { lo := 2895147004343444890308741807062599, hi := 2895147004343444890308742007062600 }
def gm3C_234 : Interval := { lo := -98735413911732634339935851988885, hi := -98735413911732634339935651988884 }
def xinvC_234 : Interval := { lo := 484921220143120755082175714230584, hi := 484921220143120755082175914230585 }
theorem p1C_ok_234 : checkIntervalSub p1C_234 (psiAtOneInt ⟨234, by decide⟩) = true := by decide +kernel
theorem d1C_ok_234 : checkIntervalSub d1C_234 (psiDerivAtOneInt ⟨234, by decide⟩) = true := by decide +kernel
theorem d50C_ok_234 : checkIntervalSub d50C_234 (psiDerivAt1_50Int ⟨234, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_234 : checkIntervalSub gm3C_234 (gMin3Int ⟨234, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_234 : checkIntervalSub xinvC_234 (xInvSqrtTwoPiList.getD 234 (ofInt 0)) = true := by decide +kernel

def p1C_235 : Interval := { lo := 911907883461891955673855649403354, hi := 911907883461891955673855849403355 }
def d1C_235 : Interval := { lo := 502801753187684423726502053270798, hi := 502801753187684423726502253270799 }
def d50C_235 : Interval := { lo := 3050103944876115554418394525822503, hi := 3050103944876115554418394725822504 }
def gm3C_235 : Interval := { lo := -98830780715884060768257180424314, hi := -98830780715884060768256980424313 }
def xinvC_235 : Interval := { lo := 504377025936097028538360275774182, hi := 504377025936097028538360475774183 }
theorem p1C_ok_235 : checkIntervalSub p1C_235 (psiAtOneInt ⟨235, by decide⟩) = true := by decide +kernel
theorem d1C_ok_235 : checkIntervalSub d1C_235 (psiDerivAtOneInt ⟨235, by decide⟩) = true := by decide +kernel
theorem d50C_ok_235 : checkIntervalSub d50C_235 (psiDerivAt1_50Int ⟨235, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_235 : checkIntervalSub gm3C_235 (gMin3Int ⟨235, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_235 : checkIntervalSub xinvC_235 (xInvSqrtTwoPiList.getD 235 (ofInt 0)) = true := by decide +kernel

def p1C_236 : Interval := { lo := 953576490797773780498451428444941, hi := 953576490797773780498451628444942 }
def d1C_236 : Interval := { lo := 523761214448417660751970428799613, hi := 523761214448417660751970628799614 }
def d50C_236 : Interval := { lo := 3215454128430377335046294357748912, hi := 3215454128430377335046294557748913 }
def gm3C_236 : Interval := { lo := -98921686448223529747483992438137, hi := -98921686448223529747483792438136 }
def xinvC_236 : Interval := { lo := 525274002528553025954262212246936, hi := 525274002528553025954262412246937 }
theorem p1C_ok_236 : checkIntervalSub p1C_236 (psiAtOneInt ⟨236, by decide⟩) = true := by decide +kernel
theorem d1C_ok_236 : checkIntervalSub d1C_236 (psiDerivAtOneInt ⟨236, by decide⟩) = true := by decide +kernel
theorem d50C_ok_236 : checkIntervalSub d50C_236 (psiDerivAt1_50Int ⟨236, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_236 : checkIntervalSub gm3C_236 (gMin3Int ⟨236, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_236 : checkIntervalSub xinvC_236 (xInvSqrtTwoPiList.getD 236 (ofInt 0)) = true := by decide +kernel

def p1C_237 : Interval := { lo := 998461056150590423013508196190731, hi := 998461056150590423013508396190732 }
def d1C_237 : Interval := { lo := 546327632515268653630910628915368, hi := 546327632515268653630910828915369 }
def d50C_237 : Interval := { lo := 3392357338585992531029171602529008, hi := 3392357338585992531029171802529009 }
def gm3C_237 : Interval := { lo := -99008227692634030156862100074359, hi := -99008227692634030156861900074358 }
def xinvC_237 : Interval := { lo := 547778438858890253940618143832978, hi := 547778438858890253940618343832979 }
theorem p1C_ok_237 : checkIntervalSub p1C_237 (psiAtOneInt ⟨237, by decide⟩) = true := by decide +kernel
theorem d1C_ok_237 : checkIntervalSub d1C_237 (psiDerivAtOneInt ⟨237, by decide⟩) = true := by decide +kernel
theorem d50C_ok_237 : checkIntervalSub d50C_237 (psiDerivAt1_50Int ⟨237, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_237 : checkIntervalSub gm3C_237 (gMin3Int ⟨237, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_237 : checkIntervalSub xinvC_237 (xInvSqrtTwoPiList.getD 237 (ofInt 0)) = true := by decide +kernel

def p1C_238 : Interval := { lo := 1046947357601250124982985759315837, hi := 1046947357601250124982985959315838 }
def d1C_238 : Interval := { lo := 570693907703544716153346476122383, hi := 570693907703544716153346676122384 }
def d50C_238 : Interval := { lo := 3582161652531991633328025223715095, hi := 3582161652531991633328025423715096 }
def gm3C_238 : Interval := { lo := -99090499050781770782805099342011, hi := -99090499050781770782804899342010 }
def xinvC_238 : Interval := { lo := 572083230095654460165882549945903, hi := 572083230095654460165882749945904 }
theorem p1C_ok_238 : checkIntervalSub p1C_238 (psiAtOneInt ⟨238, by decide⟩) = true := by decide +kernel
theorem d1C_ok_238 : checkIntervalSub d1C_238 (psiDerivAtOneInt ⟨238, by decide⟩) = true := by decide +kernel
theorem d50C_ok_238 : checkIntervalSub d50C_238 (psiDerivAt1_50Int ⟨238, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_238 : checkIntervalSub gm3C_238 (gMin3Int ⟨238, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_238 : checkIntervalSub xinvC_238 (xInvSqrtTwoPiList.getD 238 (ofInt 0)) = true := by decide +kernel

def p1C_239 : Interval := { lo := 1099485471801929666166258545539183, hi := 1099485471801929666166258745539184 }
def d1C_239 : Interval := { lo := 597085089470928322702547911575433, hi := 597085089470928322702548111575434 }
def d50C_239 : Interval := { lo := 3786442661217435248417262524999097, hi := 3786442661217435248417262724999098 }
def gm3C_239 : Interval := { lo := -99168593180671924473356889126440, hi := -99168593180671924473356689126439 }
def xinvC_239 : Interval := { lo := 598413420602149016909918989901572, hi := 598413420602149016909919189901573 }
theorem p1C_ok_239 : checkIntervalSub p1C_239 (psiAtOneInt ⟨239, by decide⟩) = true := by decide +kernel
theorem d1C_ok_239 : checkIntervalSub d1C_239 (psiDerivAtOneInt ⟨239, by decide⟩) = true := by decide +kernel
theorem d50C_ok_239 : checkIntervalSub d50C_239 (psiDerivAt1_50Int ⟨239, by decide⟩) = true := by decide +kernel
theorem gm3C_ok_239 : checkIntervalSub gm3C_239 (gMin3Int ⟨239, by decide⟩) = true := by decide +kernel
theorem xinvC_ok_239 : checkIntervalSub xinvC_239 (xInvSqrtTwoPiList.getD 239 (ofInt 0)) = true := by decide +kernel

end KomlosConjecture.Numeric.Cert.PsiCache_03

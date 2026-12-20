import Main.Numeric.Cert.ZCols_00
import Main.Numeric.Cert.ZCols_01
import Main.Numeric.Cert.ZCols_02
import Main.Numeric.Cert.ZCols_03
import Main.Numeric.Cert.ZCols_04
import Main.Numeric.Cert.ZCols_05
import Main.Numeric.Cert.ZCols_06
import Main.Numeric.Cert.ZCols_07
import Main.Grid.CertificateGrid
import Main.Numeric.Interval
import Main.Init.PotentialsInit
import Main.Numeric.Cert.ProfileConstruct
import Main.Numeric.Cert.ZColTheory
import Main.Numeric.Cert.SpeedAndE
import Mathlib.Tactic.FinCases

namespace KomlosConjecture.Numeric.Cert.ZCols

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Init.PotentialsInit
open KomlosConjecture.Numeric.Cert.ProfileConstruct
open KomlosConjecture.Numeric.Cert.ZColTheory
open KomlosConjecture.Numeric.Cert.SpeedAndE
open KomlosConjecture.Numeric.Cert.ZCols_00
open KomlosConjecture.Numeric.Cert.ZCols_01
open KomlosConjecture.Numeric.Cert.ZCols_02
open KomlosConjecture.Numeric.Cert.ZCols_03
open KomlosConjecture.Numeric.Cert.ZCols_04
open KomlosConjecture.Numeric.Cert.ZCols_05
open KomlosConjecture.Numeric.Cert.ZCols_06
open KomlosConjecture.Numeric.Cert.ZCols_07

def betaList : List Interval :=
  [colBeta_000, colBeta_001, colBeta_002, colBeta_003, colBeta_004, colBeta_005, colBeta_006, colBeta_007, colBeta_008, colBeta_009,
   colBeta_010, colBeta_011, colBeta_012, colBeta_013, colBeta_014, colBeta_015, colBeta_016, colBeta_017, colBeta_018, colBeta_019,
   colBeta_020, colBeta_021, colBeta_022, colBeta_023, colBeta_024, colBeta_025, colBeta_026, colBeta_027, colBeta_028, colBeta_029,
   colBeta_030, colBeta_031, colBeta_032, colBeta_033, colBeta_034, colBeta_035, colBeta_036, colBeta_037, colBeta_038, colBeta_039,
   colBeta_040, colBeta_041, colBeta_042, colBeta_043, colBeta_044, colBeta_045, colBeta_046, colBeta_047, colBeta_048, colBeta_049,
   colBeta_050, colBeta_051, colBeta_052, colBeta_053, colBeta_054, colBeta_055, colBeta_056, colBeta_057, colBeta_058, colBeta_059,
   colBeta_060, colBeta_061, colBeta_062, colBeta_063, colBeta_064, colBeta_065, colBeta_066, colBeta_067, colBeta_068, colBeta_069,
   colBeta_070, colBeta_071, colBeta_072, colBeta_073, colBeta_074, colBeta_075, colBeta_076, colBeta_077, colBeta_078, colBeta_079,
   colBeta_080, colBeta_081, colBeta_082, colBeta_083, colBeta_084, colBeta_085, colBeta_086, colBeta_087, colBeta_088, colBeta_089,
   colBeta_090, colBeta_091, colBeta_092, colBeta_093, colBeta_094, colBeta_095, colBeta_096, colBeta_097, colBeta_098, colBeta_099,
   colBeta_100, colBeta_101, colBeta_102, colBeta_103, colBeta_104, colBeta_105, colBeta_106, colBeta_107, colBeta_108, colBeta_109,
   colBeta_110, colBeta_111, colBeta_112, colBeta_113, colBeta_114, colBeta_115, colBeta_116, colBeta_117, colBeta_118, colBeta_119,
   colBeta_120, colBeta_121, colBeta_122, colBeta_123, colBeta_124, colBeta_125, colBeta_126, colBeta_127, colBeta_128, colBeta_129,
   colBeta_130, colBeta_131, colBeta_132, colBeta_133, colBeta_134, colBeta_135, colBeta_136, colBeta_137, colBeta_138, colBeta_139,
   colBeta_140, colBeta_141, colBeta_142, colBeta_143, colBeta_144, colBeta_145, colBeta_146, colBeta_147, colBeta_148, colBeta_149,
   colBeta_150, colBeta_151, colBeta_152, colBeta_153, colBeta_154, colBeta_155, colBeta_156, colBeta_157, colBeta_158, colBeta_159,
   colBeta_160, colBeta_161, colBeta_162, colBeta_163, colBeta_164, colBeta_165, colBeta_166, colBeta_167, colBeta_168, colBeta_169,
   colBeta_170, colBeta_171, colBeta_172, colBeta_173, colBeta_174, colBeta_175, colBeta_176, colBeta_177, colBeta_178, colBeta_179,
   colBeta_180, colBeta_181, colBeta_182, colBeta_183, colBeta_184, colBeta_185, colBeta_186, colBeta_187, colBeta_188, colBeta_189,
   colBeta_190, colBeta_191, colBeta_192, colBeta_193, colBeta_194, colBeta_195, colBeta_196, colBeta_197, colBeta_198, colBeta_199,
   colBeta_200, colBeta_201, colBeta_202, colBeta_203, colBeta_204, colBeta_205, colBeta_206, colBeta_207, colBeta_208, colBeta_209,
   colBeta_210, colBeta_211, colBeta_212, colBeta_213, colBeta_214, colBeta_215, colBeta_216, colBeta_217, colBeta_218, colBeta_219,
   colBeta_220, colBeta_221, colBeta_222, colBeta_223, colBeta_224, colBeta_225, colBeta_226, colBeta_227, colBeta_228, colBeta_229,
   colBeta_230, colBeta_231, colBeta_232, colBeta_233, colBeta_234, colBeta_235, colBeta_236, colBeta_237, colBeta_238, colBeta_239,
   { lo := 0, hi := 0 }]

def gammaList : List Interval :=
  [colGamma_000, colGamma_001, colGamma_002, colGamma_003, colGamma_004, colGamma_005, colGamma_006, colGamma_007, colGamma_008, colGamma_009,
   colGamma_010, colGamma_011, colGamma_012, colGamma_013, colGamma_014, colGamma_015, colGamma_016, colGamma_017, colGamma_018, colGamma_019,
   colGamma_020, colGamma_021, colGamma_022, colGamma_023, colGamma_024, colGamma_025, colGamma_026, colGamma_027, colGamma_028, colGamma_029,
   colGamma_030, colGamma_031, colGamma_032, colGamma_033, colGamma_034, colGamma_035, colGamma_036, colGamma_037, colGamma_038, colGamma_039,
   colGamma_040, colGamma_041, colGamma_042, colGamma_043, colGamma_044, colGamma_045, colGamma_046, colGamma_047, colGamma_048, colGamma_049,
   colGamma_050, colGamma_051, colGamma_052, colGamma_053, colGamma_054, colGamma_055, colGamma_056, colGamma_057, colGamma_058, colGamma_059,
   colGamma_060, colGamma_061, colGamma_062, colGamma_063, colGamma_064, colGamma_065, colGamma_066, colGamma_067, colGamma_068, colGamma_069,
   colGamma_070, colGamma_071, colGamma_072, colGamma_073, colGamma_074, colGamma_075, colGamma_076, colGamma_077, colGamma_078, colGamma_079,
   colGamma_080, colGamma_081, colGamma_082, colGamma_083, colGamma_084, colGamma_085, colGamma_086, colGamma_087, colGamma_088, colGamma_089,
   colGamma_090, colGamma_091, colGamma_092, colGamma_093, colGamma_094, colGamma_095, colGamma_096, colGamma_097, colGamma_098, colGamma_099,
   colGamma_100, colGamma_101, colGamma_102, colGamma_103, colGamma_104, colGamma_105, colGamma_106, colGamma_107, colGamma_108, colGamma_109,
   colGamma_110, colGamma_111, colGamma_112, colGamma_113, colGamma_114, colGamma_115, colGamma_116, colGamma_117, colGamma_118, colGamma_119,
   colGamma_120, colGamma_121, colGamma_122, colGamma_123, colGamma_124, colGamma_125, colGamma_126, colGamma_127, colGamma_128, colGamma_129,
   colGamma_130, colGamma_131, colGamma_132, colGamma_133, colGamma_134, colGamma_135, colGamma_136, colGamma_137, colGamma_138, colGamma_139,
   colGamma_140, colGamma_141, colGamma_142, colGamma_143, colGamma_144, colGamma_145, colGamma_146, colGamma_147, colGamma_148, colGamma_149,
   colGamma_150, colGamma_151, colGamma_152, colGamma_153, colGamma_154, colGamma_155, colGamma_156, colGamma_157, colGamma_158, colGamma_159,
   colGamma_160, colGamma_161, colGamma_162, colGamma_163, colGamma_164, colGamma_165, colGamma_166, colGamma_167, colGamma_168, colGamma_169,
   colGamma_170, colGamma_171, colGamma_172, colGamma_173, colGamma_174, colGamma_175, colGamma_176, colGamma_177, colGamma_178, colGamma_179,
   colGamma_180, colGamma_181, colGamma_182, colGamma_183, colGamma_184, colGamma_185, colGamma_186, colGamma_187, colGamma_188, colGamma_189,
   colGamma_190, colGamma_191, colGamma_192, colGamma_193, colGamma_194, colGamma_195, colGamma_196, colGamma_197, colGamma_198, colGamma_199,
   colGamma_200, colGamma_201, colGamma_202, colGamma_203, colGamma_204, colGamma_205, colGamma_206, colGamma_207, colGamma_208, colGamma_209,
   colGamma_210, colGamma_211, colGamma_212, colGamma_213, colGamma_214, colGamma_215, colGamma_216, colGamma_217, colGamma_218, colGamma_219,
   colGamma_220, colGamma_221, colGamma_222, colGamma_223, colGamma_224, colGamma_225, colGamma_226, colGamma_227, colGamma_228, colGamma_229,
   colGamma_230, colGamma_231, colGamma_232, colGamma_233, colGamma_234, colGamma_235, colGamma_236, colGamma_237, colGamma_238, colGamma_239,
   { lo := 0, hi := 0 }]

theorem betaList_length : betaList.length = M_grid + 1 := by decide +kernel
theorem gammaList_length : gammaList.length = M_grid + 1 := by decide +kernel

private lemma col_sound_of_ok {n : ℕ} (hn : n < M_grid) {b g : Interval}
    (hok : checkPairSub (b, g) (evalCol n speedList eList) = true) :
    Contains b (betaVal h160ProfileData (⟨n, hn⟩ : Fin M_grid).castSucc) ∧
    Contains g (gammaVal h160ProfileData (⟨n, hn⟩ : Fin M_grid).castSucc) :=
  let hs := evalCol_sound ⟨n, hn⟩ speedList_length eList_length speedList_sound eList_sound
  checkPairSub_sound hs.1 hs.2 hok

private lemma h160_col_sound (k : Fin 240) :
    Contains (betaList.getD k.val (ofInt 0))
      (betaVal h160ProfileData ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ∧
    Contains (gammaList.getD k.val (ofInt 0))
      (gammaVal h160ProfileData ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) := by
  fin_cases k
  · exact col_sound_of_ok (by decide) col_ok_000
  · exact col_sound_of_ok (by decide) col_ok_001
  · exact col_sound_of_ok (by decide) col_ok_002
  · exact col_sound_of_ok (by decide) col_ok_003
  · exact col_sound_of_ok (by decide) col_ok_004
  · exact col_sound_of_ok (by decide) col_ok_005
  · exact col_sound_of_ok (by decide) col_ok_006
  · exact col_sound_of_ok (by decide) col_ok_007
  · exact col_sound_of_ok (by decide) col_ok_008
  · exact col_sound_of_ok (by decide) col_ok_009
  · exact col_sound_of_ok (by decide) col_ok_010
  · exact col_sound_of_ok (by decide) col_ok_011
  · exact col_sound_of_ok (by decide) col_ok_012
  · exact col_sound_of_ok (by decide) col_ok_013
  · exact col_sound_of_ok (by decide) col_ok_014
  · exact col_sound_of_ok (by decide) col_ok_015
  · exact col_sound_of_ok (by decide) col_ok_016
  · exact col_sound_of_ok (by decide) col_ok_017
  · exact col_sound_of_ok (by decide) col_ok_018
  · exact col_sound_of_ok (by decide) col_ok_019
  · exact col_sound_of_ok (by decide) col_ok_020
  · exact col_sound_of_ok (by decide) col_ok_021
  · exact col_sound_of_ok (by decide) col_ok_022
  · exact col_sound_of_ok (by decide) col_ok_023
  · exact col_sound_of_ok (by decide) col_ok_024
  · exact col_sound_of_ok (by decide) col_ok_025
  · exact col_sound_of_ok (by decide) col_ok_026
  · exact col_sound_of_ok (by decide) col_ok_027
  · exact col_sound_of_ok (by decide) col_ok_028
  · exact col_sound_of_ok (by decide) col_ok_029
  · exact col_sound_of_ok (by decide) col_ok_030
  · exact col_sound_of_ok (by decide) col_ok_031
  · exact col_sound_of_ok (by decide) col_ok_032
  · exact col_sound_of_ok (by decide) col_ok_033
  · exact col_sound_of_ok (by decide) col_ok_034
  · exact col_sound_of_ok (by decide) col_ok_035
  · exact col_sound_of_ok (by decide) col_ok_036
  · exact col_sound_of_ok (by decide) col_ok_037
  · exact col_sound_of_ok (by decide) col_ok_038
  · exact col_sound_of_ok (by decide) col_ok_039
  · exact col_sound_of_ok (by decide) col_ok_040
  · exact col_sound_of_ok (by decide) col_ok_041
  · exact col_sound_of_ok (by decide) col_ok_042
  · exact col_sound_of_ok (by decide) col_ok_043
  · exact col_sound_of_ok (by decide) col_ok_044
  · exact col_sound_of_ok (by decide) col_ok_045
  · exact col_sound_of_ok (by decide) col_ok_046
  · exact col_sound_of_ok (by decide) col_ok_047
  · exact col_sound_of_ok (by decide) col_ok_048
  · exact col_sound_of_ok (by decide) col_ok_049
  · exact col_sound_of_ok (by decide) col_ok_050
  · exact col_sound_of_ok (by decide) col_ok_051
  · exact col_sound_of_ok (by decide) col_ok_052
  · exact col_sound_of_ok (by decide) col_ok_053
  · exact col_sound_of_ok (by decide) col_ok_054
  · exact col_sound_of_ok (by decide) col_ok_055
  · exact col_sound_of_ok (by decide) col_ok_056
  · exact col_sound_of_ok (by decide) col_ok_057
  · exact col_sound_of_ok (by decide) col_ok_058
  · exact col_sound_of_ok (by decide) col_ok_059
  · exact col_sound_of_ok (by decide) col_ok_060
  · exact col_sound_of_ok (by decide) col_ok_061
  · exact col_sound_of_ok (by decide) col_ok_062
  · exact col_sound_of_ok (by decide) col_ok_063
  · exact col_sound_of_ok (by decide) col_ok_064
  · exact col_sound_of_ok (by decide) col_ok_065
  · exact col_sound_of_ok (by decide) col_ok_066
  · exact col_sound_of_ok (by decide) col_ok_067
  · exact col_sound_of_ok (by decide) col_ok_068
  · exact col_sound_of_ok (by decide) col_ok_069
  · exact col_sound_of_ok (by decide) col_ok_070
  · exact col_sound_of_ok (by decide) col_ok_071
  · exact col_sound_of_ok (by decide) col_ok_072
  · exact col_sound_of_ok (by decide) col_ok_073
  · exact col_sound_of_ok (by decide) col_ok_074
  · exact col_sound_of_ok (by decide) col_ok_075
  · exact col_sound_of_ok (by decide) col_ok_076
  · exact col_sound_of_ok (by decide) col_ok_077
  · exact col_sound_of_ok (by decide) col_ok_078
  · exact col_sound_of_ok (by decide) col_ok_079
  · exact col_sound_of_ok (by decide) col_ok_080
  · exact col_sound_of_ok (by decide) col_ok_081
  · exact col_sound_of_ok (by decide) col_ok_082
  · exact col_sound_of_ok (by decide) col_ok_083
  · exact col_sound_of_ok (by decide) col_ok_084
  · exact col_sound_of_ok (by decide) col_ok_085
  · exact col_sound_of_ok (by decide) col_ok_086
  · exact col_sound_of_ok (by decide) col_ok_087
  · exact col_sound_of_ok (by decide) col_ok_088
  · exact col_sound_of_ok (by decide) col_ok_089
  · exact col_sound_of_ok (by decide) col_ok_090
  · exact col_sound_of_ok (by decide) col_ok_091
  · exact col_sound_of_ok (by decide) col_ok_092
  · exact col_sound_of_ok (by decide) col_ok_093
  · exact col_sound_of_ok (by decide) col_ok_094
  · exact col_sound_of_ok (by decide) col_ok_095
  · exact col_sound_of_ok (by decide) col_ok_096
  · exact col_sound_of_ok (by decide) col_ok_097
  · exact col_sound_of_ok (by decide) col_ok_098
  · exact col_sound_of_ok (by decide) col_ok_099
  · exact col_sound_of_ok (by decide) col_ok_100
  · exact col_sound_of_ok (by decide) col_ok_101
  · exact col_sound_of_ok (by decide) col_ok_102
  · exact col_sound_of_ok (by decide) col_ok_103
  · exact col_sound_of_ok (by decide) col_ok_104
  · exact col_sound_of_ok (by decide) col_ok_105
  · exact col_sound_of_ok (by decide) col_ok_106
  · exact col_sound_of_ok (by decide) col_ok_107
  · exact col_sound_of_ok (by decide) col_ok_108
  · exact col_sound_of_ok (by decide) col_ok_109
  · exact col_sound_of_ok (by decide) col_ok_110
  · exact col_sound_of_ok (by decide) col_ok_111
  · exact col_sound_of_ok (by decide) col_ok_112
  · exact col_sound_of_ok (by decide) col_ok_113
  · exact col_sound_of_ok (by decide) col_ok_114
  · exact col_sound_of_ok (by decide) col_ok_115
  · exact col_sound_of_ok (by decide) col_ok_116
  · exact col_sound_of_ok (by decide) col_ok_117
  · exact col_sound_of_ok (by decide) col_ok_118
  · exact col_sound_of_ok (by decide) col_ok_119
  · exact col_sound_of_ok (by decide) col_ok_120
  · exact col_sound_of_ok (by decide) col_ok_121
  · exact col_sound_of_ok (by decide) col_ok_122
  · exact col_sound_of_ok (by decide) col_ok_123
  · exact col_sound_of_ok (by decide) col_ok_124
  · exact col_sound_of_ok (by decide) col_ok_125
  · exact col_sound_of_ok (by decide) col_ok_126
  · exact col_sound_of_ok (by decide) col_ok_127
  · exact col_sound_of_ok (by decide) col_ok_128
  · exact col_sound_of_ok (by decide) col_ok_129
  · exact col_sound_of_ok (by decide) col_ok_130
  · exact col_sound_of_ok (by decide) col_ok_131
  · exact col_sound_of_ok (by decide) col_ok_132
  · exact col_sound_of_ok (by decide) col_ok_133
  · exact col_sound_of_ok (by decide) col_ok_134
  · exact col_sound_of_ok (by decide) col_ok_135
  · exact col_sound_of_ok (by decide) col_ok_136
  · exact col_sound_of_ok (by decide) col_ok_137
  · exact col_sound_of_ok (by decide) col_ok_138
  · exact col_sound_of_ok (by decide) col_ok_139
  · exact col_sound_of_ok (by decide) col_ok_140
  · exact col_sound_of_ok (by decide) col_ok_141
  · exact col_sound_of_ok (by decide) col_ok_142
  · exact col_sound_of_ok (by decide) col_ok_143
  · exact col_sound_of_ok (by decide) col_ok_144
  · exact col_sound_of_ok (by decide) col_ok_145
  · exact col_sound_of_ok (by decide) col_ok_146
  · exact col_sound_of_ok (by decide) col_ok_147
  · exact col_sound_of_ok (by decide) col_ok_148
  · exact col_sound_of_ok (by decide) col_ok_149
  · exact col_sound_of_ok (by decide) col_ok_150
  · exact col_sound_of_ok (by decide) col_ok_151
  · exact col_sound_of_ok (by decide) col_ok_152
  · exact col_sound_of_ok (by decide) col_ok_153
  · exact col_sound_of_ok (by decide) col_ok_154
  · exact col_sound_of_ok (by decide) col_ok_155
  · exact col_sound_of_ok (by decide) col_ok_156
  · exact col_sound_of_ok (by decide) col_ok_157
  · exact col_sound_of_ok (by decide) col_ok_158
  · exact col_sound_of_ok (by decide) col_ok_159
  · exact col_sound_of_ok (by decide) col_ok_160
  · exact col_sound_of_ok (by decide) col_ok_161
  · exact col_sound_of_ok (by decide) col_ok_162
  · exact col_sound_of_ok (by decide) col_ok_163
  · exact col_sound_of_ok (by decide) col_ok_164
  · exact col_sound_of_ok (by decide) col_ok_165
  · exact col_sound_of_ok (by decide) col_ok_166
  · exact col_sound_of_ok (by decide) col_ok_167
  · exact col_sound_of_ok (by decide) col_ok_168
  · exact col_sound_of_ok (by decide) col_ok_169
  · exact col_sound_of_ok (by decide) col_ok_170
  · exact col_sound_of_ok (by decide) col_ok_171
  · exact col_sound_of_ok (by decide) col_ok_172
  · exact col_sound_of_ok (by decide) col_ok_173
  · exact col_sound_of_ok (by decide) col_ok_174
  · exact col_sound_of_ok (by decide) col_ok_175
  · exact col_sound_of_ok (by decide) col_ok_176
  · exact col_sound_of_ok (by decide) col_ok_177
  · exact col_sound_of_ok (by decide) col_ok_178
  · exact col_sound_of_ok (by decide) col_ok_179
  · exact col_sound_of_ok (by decide) col_ok_180
  · exact col_sound_of_ok (by decide) col_ok_181
  · exact col_sound_of_ok (by decide) col_ok_182
  · exact col_sound_of_ok (by decide) col_ok_183
  · exact col_sound_of_ok (by decide) col_ok_184
  · exact col_sound_of_ok (by decide) col_ok_185
  · exact col_sound_of_ok (by decide) col_ok_186
  · exact col_sound_of_ok (by decide) col_ok_187
  · exact col_sound_of_ok (by decide) col_ok_188
  · exact col_sound_of_ok (by decide) col_ok_189
  · exact col_sound_of_ok (by decide) col_ok_190
  · exact col_sound_of_ok (by decide) col_ok_191
  · exact col_sound_of_ok (by decide) col_ok_192
  · exact col_sound_of_ok (by decide) col_ok_193
  · exact col_sound_of_ok (by decide) col_ok_194
  · exact col_sound_of_ok (by decide) col_ok_195
  · exact col_sound_of_ok (by decide) col_ok_196
  · exact col_sound_of_ok (by decide) col_ok_197
  · exact col_sound_of_ok (by decide) col_ok_198
  · exact col_sound_of_ok (by decide) col_ok_199
  · exact col_sound_of_ok (by decide) col_ok_200
  · exact col_sound_of_ok (by decide) col_ok_201
  · exact col_sound_of_ok (by decide) col_ok_202
  · exact col_sound_of_ok (by decide) col_ok_203
  · exact col_sound_of_ok (by decide) col_ok_204
  · exact col_sound_of_ok (by decide) col_ok_205
  · exact col_sound_of_ok (by decide) col_ok_206
  · exact col_sound_of_ok (by decide) col_ok_207
  · exact col_sound_of_ok (by decide) col_ok_208
  · exact col_sound_of_ok (by decide) col_ok_209
  · exact col_sound_of_ok (by decide) col_ok_210
  · exact col_sound_of_ok (by decide) col_ok_211
  · exact col_sound_of_ok (by decide) col_ok_212
  · exact col_sound_of_ok (by decide) col_ok_213
  · exact col_sound_of_ok (by decide) col_ok_214
  · exact col_sound_of_ok (by decide) col_ok_215
  · exact col_sound_of_ok (by decide) col_ok_216
  · exact col_sound_of_ok (by decide) col_ok_217
  · exact col_sound_of_ok (by decide) col_ok_218
  · exact col_sound_of_ok (by decide) col_ok_219
  · exact col_sound_of_ok (by decide) col_ok_220
  · exact col_sound_of_ok (by decide) col_ok_221
  · exact col_sound_of_ok (by decide) col_ok_222
  · exact col_sound_of_ok (by decide) col_ok_223
  · exact col_sound_of_ok (by decide) col_ok_224
  · exact col_sound_of_ok (by decide) col_ok_225
  · exact col_sound_of_ok (by decide) col_ok_226
  · exact col_sound_of_ok (by decide) col_ok_227
  · exact col_sound_of_ok (by decide) col_ok_228
  · exact col_sound_of_ok (by decide) col_ok_229
  · exact col_sound_of_ok (by decide) col_ok_230
  · exact col_sound_of_ok (by decide) col_ok_231
  · exact col_sound_of_ok (by decide) col_ok_232
  · exact col_sound_of_ok (by decide) col_ok_233
  · exact col_sound_of_ok (by decide) col_ok_234
  · exact col_sound_of_ok (by decide) col_ok_235
  · exact col_sound_of_ok (by decide) col_ok_236
  · exact col_sound_of_ok (by decide) col_ok_237
  · exact col_sound_of_ok (by decide) col_ok_238
  · exact col_sound_of_ok (by decide) col_ok_239

theorem h160_beta_sound (j : Fin (M_grid + 1)) :
    Contains (betaList.getD j.val (ofInt 0)) (betaVal h160ProfileData j) := by
  by_cases hlast : j.val = M_grid
  · have hj : j = ⟨M_grid, by decide⟩ := Fin.ext hlast
    rw [hj, betaVal_last_eq_zero h160ProfileData]
    have hget : betaList.getD M_grid (ofInt 0) = { lo := 0, hi := 0 } := by decide +kernel
    rw [hget]
    simp [Contains]
  · have hjlt : j.val < 240 := by
      have h : j.val < M_grid + 1 := j.isLt
      have hM : M_grid = 240 := rfl
      omega
    exact (h160_col_sound ⟨j.val, hjlt⟩).1

theorem h160_gamma_sound (j : Fin (M_grid + 1)) :
    Contains (gammaList.getD j.val (ofInt 0)) (gammaVal h160ProfileData j) := by
  by_cases hlast : j.val = M_grid
  · have hj : j = ⟨M_grid, by decide⟩ := Fin.ext hlast
    rw [hj, gammaVal_last_eq_zero h160ProfileData]
    have hget : gammaList.getD M_grid (ofInt 0) = { lo := 0, hi := 0 } := by decide +kernel
    rw [hget]
    simp [Contains]
  · have hjlt : j.val < 240 := by
      have h : j.val < M_grid + 1 := j.isLt
      have hM : M_grid = 240 := rfl
      omega
    exact (h160_col_sound ⟨j.val, hjlt⟩).2

end KomlosConjecture.Numeric.Cert.ZCols

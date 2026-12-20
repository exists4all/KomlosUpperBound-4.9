import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Main.Numeric.Interval
import Main.Numeric.CertificateData
import Main.Numeric.Cert.RowCheck
import Main.Numeric.Cert.FastLog
import Main.Numeric.Cert.GridIntervals
import Main.Numeric.Cert.ZRecurrence
import Main.Numeric.Cert.CheckRows
import Main.Numeric.Cert.LVal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Numeric.Cert.ProfileConstruct

open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable
open KomlosConjecture.Numeric.Interval
open KomlosConjecture.Numeric.CertificateData
open KomlosConjecture.Numeric.Cert.RowCheck
open KomlosConjecture.Numeric.Cert.FastLog
open KomlosConjecture.Numeric.Cert.GridIntervals
open KomlosConjecture.Numeric.Cert.ZRecurrence
open KomlosConjecture.Numeric.Cert.CheckRows
open KomlosConjecture.Numeric.Cert.LVal

set_option maxRecDepth 8192

/-! ## 1. Row-Level Structural Theorems -/

private lemma all_nil_eq {α : Type*} (p : α → Bool) : ([] : List α).all p = true := by
  simp

private lemma all_cons10 {α : Type*} {p : α → Bool}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α} {l : List α}
    (h0 : p a0 = true) (h1 : p a1 = true) (h2 : p a2 = true) (h3 : p a3 = true)
    (h4 : p a4 = true) (h5 : p a5 = true) (h6 : p a6 = true) (h7 : p a7 = true)
    (h8 : p a8 = true) (h9 : p a9 = true) (hl : l.all p = true) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: l).all p = true := by
  rw [List.all_cons, h0, List.all_cons, h1, List.all_cons, h2, List.all_cons, h3,
      List.all_cons, h4, List.all_cons, h5, List.all_cons, h6, List.all_cons, h7,
      List.all_cons, h8, List.all_cons, h9, hl]
  rfl

private lemma list_all_getD {α : Type*} {p : α → Bool} {l : List α} (d : α)
    (h : l.all p = true) {k : ℕ} (hk : k < l.length) : p (l.getD k d) = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    cases k with
    | zero =>
      rw [List.getD_cons_zero]
      exact h.1
    | succ m =>
      rw [List.getD_cons_succ]
      exact ih h.2 (by simp only [List.length_cons] at hk; omega)

private lemma qRows_length : qRows.length = N_grid := rfl

private lemma checkAllRows : qRows.all checkRow = true := by
  dsimp only [qRows]
  exact
    all_cons10 row_ok_000 row_ok_001 row_ok_002 row_ok_003 row_ok_004 row_ok_005 row_ok_006 row_ok_007 row_ok_008 row_ok_009 <|
    all_cons10 row_ok_010 row_ok_011 row_ok_012 row_ok_013 row_ok_014 row_ok_015 row_ok_016 row_ok_017 row_ok_018 row_ok_019 <|
    all_cons10 row_ok_020 row_ok_021 row_ok_022 row_ok_023 row_ok_024 row_ok_025 row_ok_026 row_ok_027 row_ok_028 row_ok_029 <|
    all_cons10 row_ok_030 row_ok_031 row_ok_032 row_ok_033 row_ok_034 row_ok_035 row_ok_036 row_ok_037 row_ok_038 row_ok_039 <|
    all_cons10 row_ok_040 row_ok_041 row_ok_042 row_ok_043 row_ok_044 row_ok_045 row_ok_046 row_ok_047 row_ok_048 row_ok_049 <|
    all_cons10 row_ok_050 row_ok_051 row_ok_052 row_ok_053 row_ok_054 row_ok_055 row_ok_056 row_ok_057 row_ok_058 row_ok_059 <|
    all_cons10 row_ok_060 row_ok_061 row_ok_062 row_ok_063 row_ok_064 row_ok_065 row_ok_066 row_ok_067 row_ok_068 row_ok_069 <|
    all_cons10 row_ok_070 row_ok_071 row_ok_072 row_ok_073 row_ok_074 row_ok_075 row_ok_076 row_ok_077 row_ok_078 row_ok_079 <|
    all_cons10 row_ok_080 row_ok_081 row_ok_082 row_ok_083 row_ok_084 row_ok_085 row_ok_086 row_ok_087 row_ok_088 row_ok_089 <|
    all_cons10 row_ok_090 row_ok_091 row_ok_092 row_ok_093 row_ok_094 row_ok_095 row_ok_096 row_ok_097 row_ok_098 row_ok_099 <|
    all_cons10 row_ok_100 row_ok_101 row_ok_102 row_ok_103 row_ok_104 row_ok_105 row_ok_106 row_ok_107 row_ok_108 row_ok_109 <|
    all_cons10 row_ok_110 row_ok_111 row_ok_112 row_ok_113 row_ok_114 row_ok_115 row_ok_116 row_ok_117 row_ok_118 row_ok_119 <|
    all_cons10 row_ok_120 row_ok_121 row_ok_122 row_ok_123 row_ok_124 row_ok_125 row_ok_126 row_ok_127 row_ok_128 row_ok_129 <|
    all_cons10 row_ok_130 row_ok_131 row_ok_132 row_ok_133 row_ok_134 row_ok_135 row_ok_136 row_ok_137 row_ok_138 row_ok_139 <|
    all_cons10 row_ok_140 row_ok_141 row_ok_142 row_ok_143 row_ok_144 row_ok_145 row_ok_146 row_ok_147 row_ok_148 row_ok_149 <|
    all_cons10 row_ok_150 row_ok_151 row_ok_152 row_ok_153 row_ok_154 row_ok_155 row_ok_156 row_ok_157 row_ok_158 row_ok_159 (all_nil_eq checkRow)

lemma h160_row_ok (i : Fin N_grid) : checkRow (qRows.getD i.val []) = true :=
  list_all_getD [] checkAllRows (by rw [qRows_length]; exact i.isLt)

lemma h160_row_bounds (i : Fin N_grid) :
    (qRows.getD i.val []).length = M_grid ∧
    (∀ j : Fin M_grid, 5 * (qRows.getD i.val []).getD j.val 0 ≤ 4 * qScale) ∧
    (∀ j : Fin M_grid, (qRows.getD i.val []).getD j.val 0 < qScale) ∧
    Antitone (fun j : Fin M_grid => (qRows.getD i.val []).getD j.val 0) :=
  checkRow_sound (h160_row_ok i)

lemma h160_qVal_le_four_fifths (i : Fin N_grid) (j : Fin M_grid) : 5 * qVal i j ≤ 4 * qScale := by
  rw [qVal_eq_row_getD i (qRows.getD i.val []) rfl j]
  exact (h160_row_bounds i).2.1 j

lemma h160_qVal_lt_scale (i : Fin N_grid) (j : Fin M_grid) : qVal i j < qScale := by
  rw [qVal_eq_row_getD i (qRows.getD i.val []) rfl j]
  exact (h160_row_bounds i).2.2.1 j

lemma h160_qVal_antitone (i : Fin N_grid) : Antitone (fun j : Fin M_grid => qVal i j) := by
  intro j₁ j₂ hj
  exact (h160_row_bounds i).2.2.2 hj

/-! ## 2. Certified `LIntList` Assembly, Non-Circular Soundness, and Antitonicity -/

def LIntList : List Interval := [
  LInt_000, LInt_001, LInt_002, LInt_003, LInt_004, LInt_005, LInt_006, LInt_007, LInt_008, LInt_009,
  LInt_010, LInt_011, LInt_012, LInt_013, LInt_014, LInt_015, LInt_016, LInt_017, LInt_018, LInt_019,
  LInt_020, LInt_021, LInt_022, LInt_023, LInt_024, LInt_025, LInt_026, LInt_027, LInt_028, LInt_029,
  LInt_030, LInt_031, LInt_032, LInt_033, LInt_034, LInt_035, LInt_036, LInt_037, LInt_038, LInt_039,
  LInt_040, LInt_041, LInt_042, LInt_043, LInt_044, LInt_045, LInt_046, LInt_047, LInt_048, LInt_049,
  LInt_050, LInt_051, LInt_052, LInt_053, LInt_054, LInt_055, LInt_056, LInt_057, LInt_058, LInt_059,
  LInt_060, LInt_061, LInt_062, LInt_063, LInt_064, LInt_065, LInt_066, LInt_067, LInt_068, LInt_069,
  LInt_070, LInt_071, LInt_072, LInt_073, LInt_074, LInt_075, LInt_076, LInt_077, LInt_078, LInt_079,
  LInt_080, LInt_081, LInt_082, LInt_083, LInt_084, LInt_085, LInt_086, LInt_087, LInt_088, LInt_089,
  LInt_090, LInt_091, LInt_092, LInt_093, LInt_094, LInt_095, LInt_096, LInt_097, LInt_098, LInt_099,
  LInt_100, LInt_101, LInt_102, LInt_103, LInt_104, LInt_105, LInt_106, LInt_107, LInt_108, LInt_109,
  LInt_110, LInt_111, LInt_112, LInt_113, LInt_114, LInt_115, LInt_116, LInt_117, LInt_118, LInt_119,
  LInt_120, LInt_121, LInt_122, LInt_123, LInt_124, LInt_125, LInt_126, LInt_127, LInt_128, LInt_129,
  LInt_130, LInt_131, LInt_132, LInt_133, LInt_134, LInt_135, LInt_136, LInt_137, LInt_138, LInt_139,
  LInt_140, LInt_141, LInt_142, LInt_143, LInt_144, LInt_145, LInt_146, LInt_147, LInt_148, LInt_149,
  LInt_150, LInt_151, LInt_152, LInt_153, LInt_154, LInt_155, LInt_156, LInt_157, LInt_158, LInt_159
]

lemma LIntList_length : LIntList.length = N_grid := rfl

lemma LValFromH_eq_neg_log_sum (i : Fin N_grid) :
    LValFromH hReal i = ∑ j : Fin M_grid, dxGrid j * (-Real.log (1 - hReal i j)) := by
  let hRow : Fin M_grid → ℝ := fun k => hReal i k
  let hRowExt : Fin (M_grid + 1) → ℝ := Fin.snoc hRow 0
  have hlast : hRowExt (Fin.last M_grid) = 0 := by
    dsimp [hRowExt]
    rw [Fin.snoc_last]
  have hcast : ∀ k : Fin M_grid, hRowExt k.castSucc = hRow k := by
    intro k
    dsimp [hRowExt]
    rw [Fin.snoc_castSucc]
  have hhExt_lt_one : ∀ j : Fin (M_grid + 1), hRowExt j < 1 := by
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hlast]
      exact zero_lt_one
    · rw [hcast k]
      exact hReal_lt_one_of_qVal_lt (h160_qVal_lt_scale i k)
  let f : Fin (M_grid + 1) → ℝ := fun j => -Real.log (1 - hRowExt j)
  have hlast_idx : (⟨M_grid, by decide⟩ : Fin (M_grid + 1)) = Fin.last M_grid := by
    rw [Fin.ext_iff, Fin.val_last]
  have hf0 : f ⟨M_grid, by decide⟩ = 0 := by
    dsimp [f]
    rw [hlast_idx, hlast, sub_zero, Real.log_one, neg_zero]
  have hsum :
      LValFromH hReal i = ∑ j : Fin M_grid, xGrid j.succ * (f j.castSucc - f j.succ) := by
    unfold LValFromH ellFromH
    refine Finset.sum_congr rfl ?_
    intro j _
    have h1 : 1 - hRowExt j.succ ≠ 0 := (sub_pos.mpr (hhExt_lt_one j.succ)).ne'
    have h2 : 1 - hRowExt j.castSucc ≠ 0 := (sub_pos.mpr (hhExt_lt_one j.castSucc)).ne'
    change xGrid j.succ * Real.log ((1 - hRowExt j.succ) / (1 - hRowExt j.castSucc)) =
      xGrid j.succ * (f j.castSucc - f j.succ)
    rw [Real.log_div h1 h2]
    dsimp [f]
    ring
  rw [hsum, sum_dxGrid_sub f hf0]
  refine Finset.sum_congr rfl ?_
  intro j _
  change dxGrid j * (-Real.log (1 - hRowExt j.castSucc)) = dxGrid j * (-Real.log (1 - hRow j))
  rw [hcast j]

private lemma map_nil_eq {α β : Type*} (f : α → β) : ([] : List α).map f = [] := by
  simp

private lemma map_cons10 {α β : Type*} {f : α → β}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : α}
    {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : β} {l₁ : List α} {l₂ : List β}
    (h0 : f a0 = b0) (h1 : f a1 = b1) (h2 : f a2 = b2) (h3 : f a3 = b3)
    (h4 : f a4 = b4) (h5 : f a5 = b5) (h6 : f a6 = b6) (h7 : f a7 = b7)
    (h8 : f a8 = b8) (h9 : f a9 = b9) (hl : l₁.map f = l₂) :
    (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: l₁).map f =
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: l₂ := by
  rw [List.map_cons, h0, List.map_cons, h1, List.map_cons, h2, List.map_cons, h3,
      List.map_cons, h4, List.map_cons, h5, List.map_cons, h6, List.map_cons, h7,
      List.map_cons, h8, List.map_cons, h9, hl]

private lemma map_getD_of_lt {α β : Type*} (f : α → β) (l : List α) (d₁ : α) (d₂ : β)
    {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d₂ = f (l.getD k d₁) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero =>
      rw [List.map_cons, List.getD_cons_zero, List.getD_cons_zero]
    | succ m =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      exact ih (by simp only [List.length_cons] at hk; omega)

private lemma LIntList_eq_map :
    qRows.map (fun r => LValRowInterval r dxIntList) = LIntList := by
  dsimp only [qRows, LIntList]
  exact
    map_cons10 LInt_000_eq LInt_001_eq LInt_002_eq LInt_003_eq LInt_004_eq LInt_005_eq LInt_006_eq LInt_007_eq LInt_008_eq LInt_009_eq <|
    map_cons10 LInt_010_eq LInt_011_eq LInt_012_eq LInt_013_eq LInt_014_eq LInt_015_eq LInt_016_eq LInt_017_eq LInt_018_eq LInt_019_eq <|
    map_cons10 LInt_020_eq LInt_021_eq LInt_022_eq LInt_023_eq LInt_024_eq LInt_025_eq LInt_026_eq LInt_027_eq LInt_028_eq LInt_029_eq <|
    map_cons10 LInt_030_eq LInt_031_eq LInt_032_eq LInt_033_eq LInt_034_eq LInt_035_eq LInt_036_eq LInt_037_eq LInt_038_eq LInt_039_eq <|
    map_cons10 LInt_040_eq LInt_041_eq LInt_042_eq LInt_043_eq LInt_044_eq LInt_045_eq LInt_046_eq LInt_047_eq LInt_048_eq LInt_049_eq <|
    map_cons10 LInt_050_eq LInt_051_eq LInt_052_eq LInt_053_eq LInt_054_eq LInt_055_eq LInt_056_eq LInt_057_eq LInt_058_eq LInt_059_eq <|
    map_cons10 LInt_060_eq LInt_061_eq LInt_062_eq LInt_063_eq LInt_064_eq LInt_065_eq LInt_066_eq LInt_067_eq LInt_068_eq LInt_069_eq <|
    map_cons10 LInt_070_eq LInt_071_eq LInt_072_eq LInt_073_eq LInt_074_eq LInt_075_eq LInt_076_eq LInt_077_eq LInt_078_eq LInt_079_eq <|
    map_cons10 LInt_080_eq LInt_081_eq LInt_082_eq LInt_083_eq LInt_084_eq LInt_085_eq LInt_086_eq LInt_087_eq LInt_088_eq LInt_089_eq <|
    map_cons10 LInt_090_eq LInt_091_eq LInt_092_eq LInt_093_eq LInt_094_eq LInt_095_eq LInt_096_eq LInt_097_eq LInt_098_eq LInt_099_eq <|
    map_cons10 LInt_100_eq LInt_101_eq LInt_102_eq LInt_103_eq LInt_104_eq LInt_105_eq LInt_106_eq LInt_107_eq LInt_108_eq LInt_109_eq <|
    map_cons10 LInt_110_eq LInt_111_eq LInt_112_eq LInt_113_eq LInt_114_eq LInt_115_eq LInt_116_eq LInt_117_eq LInt_118_eq LInt_119_eq <|
    map_cons10 LInt_120_eq LInt_121_eq LInt_122_eq LInt_123_eq LInt_124_eq LInt_125_eq LInt_126_eq LInt_127_eq LInt_128_eq LInt_129_eq <|
    map_cons10 LInt_130_eq LInt_131_eq LInt_132_eq LInt_133_eq LInt_134_eq LInt_135_eq LInt_136_eq LInt_137_eq LInt_138_eq LInt_139_eq <|
    map_cons10 LInt_140_eq LInt_141_eq LInt_142_eq LInt_143_eq LInt_144_eq LInt_145_eq LInt_146_eq LInt_147_eq LInt_148_eq LInt_149_eq <|
    map_cons10 LInt_150_eq LInt_151_eq LInt_152_eq LInt_153_eq LInt_154_eq LInt_155_eq LInt_156_eq LInt_157_eq LInt_158_eq LInt_159_eq
      (map_nil_eq (fun r => LValRowInterval r dxIntList))

lemma LIntList_sound_aux (i : Fin N_grid) :
    Contains (LIntList.getD i.val (ofInt 0)) (LValFromH hReal i) := by
  let r : List ℕ := qRows.getD i.val []
  have hget : LIntList.getD i.val (ofInt 0) = LValRowInterval r dxIntList := by
    rw [← LIntList_eq_map]
    exact map_getD_of_lt (fun row => LValRowInterval row dxIntList) qRows [] (ofInt 0)
      (by rw [qRows_length]; exact i.isLt)
  have hbounds := h160_row_bounds i
  have hlen_r : r.length = dxIntList.length := by
    rw [hbounds.1, dxIntList_length]
  have h5 : ∀ j < r.length, 5 * r.getD j 0 ≤ 4 * qLogScale := by
    intro j hj
    have hjM : j < M_grid := by
      rw [hbounds.1] at hj
      exact hj
    have hq_eq : qLogScale = qScale := rfl
    rw [hq_eq]
    exact hbounds.2.1 ⟨j, hjM⟩
  let f : ℕ → ℝ := fun j => if hj : j < M_grid then dxGrid ⟨j, hj⟩ else 0
  have hdxs : ∀ j < dxIntList.length, Contains (dxIntList.getD j (ofInt 0)) (f j) := by
    intro j hj
    have hjM : j < M_grid := by
      rw [dxIntList_length] at hj
      exact hj
    dsimp only [f]
    rw [dite_eq_left hjM]
    exact dxIntList_sound ⟨j, hjM⟩
  have hrow := LValRowInterval_sound hlen_r h5 hdxs
  have hsum :
      (∑ j ∈ Finset.range r.length,
        f j * (-Real.log (1 - (r.getD j 0 : ℝ) / qLogScale))) =
      LValFromH hReal i := by
    have hscale_eq : (qLogScale : ℝ) = (qScale : ℝ) := rfl
    rw [hbounds.1, ← Fin.sum_univ_eq_sum_range
      (fun j => f j * (-Real.log (1 - (r.getD j 0 : ℝ) / qLogScale))) M_grid,
      LValFromH_eq_neg_log_sum i]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rw [dite_eq_left j.isLt, hReal_eq_qVal_div i j,
      qVal_eq_row_getD i r rfl j, hscale_eq]
  rw [hget, ← hsum]
  exact hrow

def checkLIntAntitone : List Interval → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (b.hi ≤ a.lo) && checkLIntAntitone (b :: rest)

lemma LIntList_antitone_check : checkLIntAntitone LIntList = true := by decide

private lemma checkLIntAntitone_succ_le {l : List Interval} (h : checkLIntAntitone l = true)
    {k : ℕ} (hk : k + 1 < l.length) :
    (l.getD (k + 1) (ofInt 0)).hi ≤ (l.getD k (ofInt 0)).lo := by
  induction l generalizing k with
  | nil =>
    simp at hk
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hk
      omega
    | cons b rest =>
      change (decide (b.hi ≤ a.lo) && checkLIntAntitone (b :: rest)) = true at h
      rw [Bool.and_eq_true] at h
      rcases h with ⟨hab, hrest⟩
      cases k with
      | zero =>
        rw [List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_zero]
        exact of_decide_eq_true hab
      | succ m =>
        rw [List.getD_cons_succ, List.getD_cons_succ]
        have hm : m + 1 < (b :: rest).length := by
          rw [List.length_cons] at hk
          omega
        exact ih hrest hm

lemma h160_L_antitone : Antitone (LValFromH hReal) := by
  refine antitone_of_succ_le_fin ?_
  intro k hk
  have hhi_lo : (LIntList.getD (k + 1) (ofInt 0)).hi ≤ (LIntList.getD k (ofInt 0)).lo :=
    checkLIntAntitone_succ_le LIntList_antitone_check (by rw [LIntList_length]; exact hk)
  have h1 : Contains (LIntList.getD (k + 1) (ofInt 0)) (LValFromH hReal ⟨k + 1, hk⟩) :=
    LIntList_sound_aux ⟨k + 1, hk⟩
  have h2 : Contains (LIntList.getD k (ofInt 0)) (LValFromH hReal ⟨k, Nat.lt_of_succ_lt hk⟩) :=
    LIntList_sound_aux ⟨k, Nat.lt_of_succ_lt hk⟩
  exact contains_le_of_hi_le_lo hhi_lo h1 h2

/-! ## 3. Certified `h160ProfileData` Construction -/

noncomputable def h160ProfileData : ProfileData where
  h := hReal
  h_nonneg := hReal_nonneg
  h_lt_one := fun i j => hReal_lt_one_of_qVal_lt (h160_qVal_lt_scale i j)
  h_antitone := fun i => hReal_antitone_of_qVal_antitone (h160_qVal_antitone i)
  L_antitone := h160_L_antitone

lemma h160_LIntList_sound (i : Fin N_grid) :
    Contains (LIntList.getD i.val (ofInt 0)) (h160ProfileData.LVal i) :=
  LIntList_sound_aux i

lemma h160_row_sound (i : Fin N_grid) :
    (qRows.getD i.val []).length = M_grid ∧
    (∀ j : Fin M_grid, h160ProfileData.h i j = ((qRows.getD i.val []).getD j.val 0 : ℝ) / 10000000) ∧
    (∀ j : Fin M_grid, 5 * (qRows.getD i.val []).getD j.val 0 ≤ 4 * 10000000) := by
  refine ⟨(h160_row_bounds i).1, ?_, ?_⟩
  · intro j
    change hReal i j = ((qRows.getD i.val []).getD j.val 0 : ℝ) / 10000000
    rw [hReal_eq_qVal_div i j, qVal_eq_row_getD i (qRows.getD i.val []) rfl j]
    have hscale : (qScale : ℝ) = 10000000 := by
      unfold qScale
      norm_num
    rw [hscale]
  · intro j
    change 5 * (qRows.getD i.val []).getD j.val 0 ≤ 4 * qScale
    exact (h160_row_bounds i).2.1 j

/-! ## 4. Certified Multi-Step Recurrence `foldStepZ` and Soundness -/

def foldStepZ (start count : ℕ) (st : ZState) : ZState :=
  match count with
  | 0 => st
  | c + 1 =>
    let r := qRows.getD start []
    let LI := LIntList.getD start (ofInt 0)
    let LNextI :=
      if start + 1 < N_grid then LIntList.getD (start + 1) (ofInt 0) else { lo := 0, hi := 0 }
    foldStepZ (start + 1) c (stepZState start r LI LNextI st)

private lemma zeroInterval_sound : Contains { lo := 0, hi := 0 } 0 := by
  constructor
  · change ((0 : ℤ) : ℝ) / (Q_den : ℝ) ≤ 0
    rw [Int.cast_zero, zero_div]
  · change 0 ≤ ((0 : ℤ) : ℝ) / (Q_den : ℝ)
    rw [Int.cast_zero, zero_div]

private lemma zStateSound_congr {P : ProfileData} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {hk₁ : k₁ ≤ N_grid} {hk₂ : k₂ ≤ N_grid} {st₁ st₂ : ZState} (hst_eq : st₁ = st₂)
    (h : ZStateSound P k₁ hk₁ st₁) : ZStateSound P k₂ hk₂ st₂ := by
  subst hk
  subst hst_eq
  exact h

lemma foldStepZ_sound (start count : ℕ) (hbound : start + count ≤ N_grid)
    {st : ZState} (hst : ZStateSound h160ProfileData start (by omega) st) :
    ZStateSound h160ProfileData (start + count) hbound (foldStepZ start count st) := by
  induction count generalizing start st with
  | zero =>
    dsimp only [foldStepZ]
    exact hst
  | succ c ih =>
    have hstart_lt : start < N_grid := by omega
    let idx : Fin N_grid := ⟨start, hstart_lt⟩
    let r : List ℕ := qRows.getD start []
    let LI : Interval := LIntList.getD start (ofInt 0)
    let LNextI : Interval :=
      if start + 1 < N_grid then LIntList.getD (start + 1) (ofInt 0) else { lo := 0, hi := 0 }
    have hrow := h160_row_sound idx
    have hL : Contains LI (h160ProfileData.LVal idx) :=
      h160_LIntList_sound idx
    have hLNext :
        Contains LNextI
          ((Fin.snoc h160ProfileData.LVal 0 : Fin (N_grid + 1) → ℝ)
            ⟨start + 1, Nat.succ_lt_succ hstart_lt⟩) := by
      by_cases hnext : start + 1 < N_grid
      · dsimp only [LNextI]
        rw [ite_eq_left hnext]
        let idxNext : Fin N_grid := ⟨start + 1, hnext⟩
        have hidx_eq :
            (⟨start + 1, Nat.succ_lt_succ hstart_lt⟩ : Fin (N_grid + 1)) = idxNext.castSucc :=
          Fin.ext rfl
        rw [hidx_eq, Fin.snoc_castSucc]
        exact h160_LIntList_sound idxNext
      · dsimp only [LNextI]
        rw [ite_eq_right hnext]
        have hlast_val : start + 1 = N_grid := by omega
        have hidx_eq :
            (⟨start + 1, Nat.succ_lt_succ hstart_lt⟩ : Fin (N_grid + 1)) = Fin.last N_grid := by
          rw [Fin.ext_iff, Fin.val_last]
          exact hlast_val
        rw [hidx_eq, Fin.snoc_last]
        exact zeroInterval_sound
    have hst' :
        ZStateSound h160ProfileData (start + 1) hstart_lt (stepZState start r LI LNextI st) :=
      stepZState_sound hstart_lt hrow.1 hrow.2.1 hrow.2.2 hL hLNext hst
    have hbound' : (start + 1) + c ≤ N_grid := by omega
    have hres :
        ZStateSound h160ProfileData ((start + 1) + c) hbound'
          (foldStepZ (start + 1) c (stepZState start r LI LNextI st)) :=
      ih (start + 1) hbound' hst'
    exact zStateSound_congr (by omega) rfl hres

end KomlosConjecture.Numeric.Cert.ProfileConstruct

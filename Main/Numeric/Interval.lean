import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Numeric.Interval

/-- Fixed decimal denominator `10 ^ 32` for integer-pair interval arithmetic. -/
def Q_den : ℕ := 10 ^ 32

lemma Q_den_pos_nat : 0 < Q_den := by
  unfold Q_den
  positivity

lemma Q_den_pos_int : (0 : ℤ) < (Q_den : ℤ) := by
  unfold Q_den
  positivity

lemma Q_den_pos : (0 : ℝ) < (Q_den : ℝ) := by
  norm_num [Q_den]

lemma Q_den_ne_zero : (Q_den : ℝ) ≠ 0 :=
  Q_den_pos.ne'

set_option linter.dupNamespace false in
/-- Closed interval `[lo / Q_den, hi / Q_den]` represented by a pair of integers. -/
structure Interval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Enclosure predicate stating that `x : ℝ` lies in `[I.lo / Q_den, I.hi / Q_den]`. -/
def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) / Q_den ≤ x ∧ x ≤ (I.hi : ℝ) / Q_den

/-- Floor integer division (`⌊n / d⌋` for `0 < d`). -/
def floorDiv (n d : ℤ) : ℤ :=
  n.ediv d

/-- Ceiling integer division (`⌈n / d⌉` for `0 < d`). -/
def ceilDiv (n d : ℤ) : ℤ :=
  -((-n).ediv d)

lemma floorDiv_mul_le (n d : ℤ) (hd : 0 < d) : floorDiv n d * d ≤ n := by
  have h1 : (n / d) * d + n % d = n := Int.ediv_mul_add_emod n d
  have h2 : 0 ≤ n % d := Int.emod_nonneg n (ne_of_gt hd)
  change (n / d) * d ≤ n
  linarith

lemma floorDiv_sound (n d : ℤ) (hd : 0 < d) :
    (floorDiv n d : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
  have h : ((floorDiv n d * d : ℤ) : ℝ) ≤ (n : ℝ) :=
    Int.cast_le.mpr (floorDiv_mul_le n d hd)
  simpa only [Int.cast_mul] using h

lemma le_ceilDiv_mul (n d : ℤ) (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  have h : floorDiv (-n) d * d ≤ -n := floorDiv_mul_le (-n) d hd
  have heq : ceilDiv n d * d = -(floorDiv (-n) d * d) := by
    unfold ceilDiv floorDiv
    ring
  linarith

lemma ceilDiv_sound (n d : ℤ) (hd : 0 < d) :
    (n : ℝ) ≤ (ceilDiv n d : ℝ) * (d : ℝ) := by
  have h : (n : ℝ) ≤ ((ceilDiv n d * d : ℤ) : ℝ) :=
    Int.cast_le.mpr (le_ceilDiv_mul n d hd)
  simpa only [Int.cast_mul] using h

/-- Exact interval representing an integer `k`. -/
def ofInt (k : ℤ) : Interval :=
  { lo := k * Q_den, hi := k * Q_den }

lemma ofInt_sound (k : ℤ) : Contains (ofInt k) (k : ℝ) := by
  have hEq : ((k * (Q_den : ℤ) : ℤ) : ℝ) / (Q_den : ℝ) = (k : ℝ) := by
    simp only [Int.cast_mul, Int.cast_natCast]
    exact mul_div_cancel_right₀ (k : ℝ) Q_den_ne_zero
  exact ⟨le_of_eq hEq, le_of_eq hEq.symm⟩

/-- Outward-rounded interval enclosure for a rational number `q`. -/
def ofRat (q : ℚ) : Interval :=
  { lo := floorDiv (q.num * Q_den) q.den
    hi := ceilDiv (q.num * Q_den) q.den }

lemma ofRat_sound (q : ℚ) : Contains (ofRat q) (q : ℝ) := by
  have hqden_pos_int : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  have hqden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  constructor
  · have hfloor : (floorDiv (q.num * Q_den) q.den : ℝ) * (q.den : ℝ) ≤
        (q.num : ℝ) * (Q_den : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        floorDiv_sound (q.num * Q_den) q.den hqden_pos_int
    change (floorDiv (q.num * Q_den) q.den : ℝ) / (Q_den : ℝ) ≤ (q : ℝ)
    rw [hq_eq, div_le_div_iff₀ Q_den_pos hqden_pos]
    exact hfloor
  · have hceil : (q.num : ℝ) * (Q_den : ℝ) ≤
        (ceilDiv (q.num * Q_den) q.den : ℝ) * (q.den : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        ceilDiv_sound (q.num * Q_den) q.den hqden_pos_int
    change (q : ℝ) ≤ (ceilDiv (q.num * Q_den) q.den : ℝ) / (Q_den : ℝ)
    rw [hq_eq, div_le_div_iff₀ hqden_pos Q_den_pos]
    exact hceil

/-- Interval addition. -/
def add (I J : Interval) : Interval :=
  { lo := I.lo + J.lo, hi := I.hi + J.hi }

lemma add_sound {I J : Interval} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (add I J) (x + y) := by
  simp only [Contains, add, Int.cast_add, add_div]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Interval negation. -/
def neg (I : Interval) : Interval :=
  { lo := -I.hi, hi := -I.lo }

lemma neg_sound {I : Interval} {x : ℝ}
    (hx : Contains I x) : Contains (neg I) (-x) := by
  simp only [Contains, neg, Int.cast_neg, neg_div]
  constructor <;> linarith [hx.1, hx.2]

/-- Interval subtraction. -/
def sub (I J : Interval) : Interval :=
  { lo := I.lo - J.hi, hi := I.hi - J.lo }

lemma sub_sound {I J : Interval} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (sub I J) (x - y) := by
  simp only [Contains, sub, Int.cast_sub, sub_div]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Outward-rounded interval multiplication. -/
def mul (I J : Interval) : Interval :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  { lo := floorDiv pmin Q_den, hi := ceilDiv pmax Q_den }

private lemma le_mul_of_mem_interval {c l₁ u₁ l₂ u₂ a b : ℝ}
    (h1 : c ≤ l₁ * l₂) (h2 : c ≤ l₁ * u₂) (h3 : c ≤ u₁ * l₂) (h4 : c ≤ u₁ * u₂)
    (ha : l₁ ≤ a ∧ a ≤ u₁) (hb : l₂ ≤ b ∧ b ≤ u₂) : c ≤ a * b := by
  rcases le_total 0 b with hb0 | hb0
  · have hab : l₁ * b ≤ a * b := mul_le_mul_of_nonneg_right ha.1 hb0
    rcases le_total 0 l₁ with hl1 | hl1
    · exact h1.trans ((mul_le_mul_of_nonneg_left hb.1 hl1).trans hab)
    · exact h2.trans ((mul_le_mul_of_nonpos_left hb.2 hl1).trans hab)
  · have hab : u₁ * b ≤ a * b := mul_le_mul_of_nonpos_right ha.2 hb0
    rcases le_total 0 u₁ with hu1 | hu1
    · exact h3.trans ((mul_le_mul_of_nonneg_left hb.1 hu1).trans hab)
    · exact h4.trans ((mul_le_mul_of_nonpos_left hb.2 hu1).trans hab)

private lemma mul_le_of_mem_interval {d l₁ u₁ l₂ u₂ a b : ℝ}
    (h1 : l₁ * l₂ ≤ d) (h2 : l₁ * u₂ ≤ d) (h3 : u₁ * l₂ ≤ d) (h4 : u₁ * u₂ ≤ d)
    (ha : l₁ ≤ a ∧ a ≤ u₁) (hb : l₂ ≤ b ∧ b ≤ u₂) : a * b ≤ d := by
  rcases le_total 0 b with hb0 | hb0
  · have hab : a * b ≤ u₁ * b := mul_le_mul_of_nonneg_right ha.2 hb0
    rcases le_total 0 u₁ with hu1 | hu1
    · exact hab.trans ((mul_le_mul_of_nonneg_left hb.2 hu1).trans h4)
    · exact hab.trans ((mul_le_mul_of_nonpos_left hb.1 hu1).trans h3)
  · have hab : a * b ≤ l₁ * b := mul_le_mul_of_nonpos_right ha.1 hb0
    rcases le_total 0 l₁ with hl1 | hl1
    · exact hab.trans ((mul_le_mul_of_nonneg_left hb.2 hl1).trans h2)
    · exact hab.trans ((mul_le_mul_of_nonpos_left hb.1 hl1).trans h1)

lemma mul_sound {I J : Interval} {x y : ℝ}
    (hx : Contains I x) (hy : Contains J y) : Contains (mul I J) (x * y) := by
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  let pmin := min (min p1 p2) (min p3 p4)
  let pmax := max (max p1 p2) (max p3 p4)
  have ha : (I.lo : ℝ) ≤ x * (Q_den : ℝ) ∧ x * (Q_den : ℝ) ≤ (I.hi : ℝ) :=
    ⟨(div_le_iff₀ Q_den_pos).mp hx.1, (le_div_iff₀ Q_den_pos).mp hx.2⟩
  have hb : (J.lo : ℝ) ≤ y * (Q_den : ℝ) ∧ y * (Q_den : ℝ) ≤ (J.hi : ℝ) :=
    ⟨(div_le_iff₀ Q_den_pos).mp hy.1, (le_div_iff₀ Q_den_pos).mp hy.2⟩
  have hp1_min : (pmin : ℝ) ≤ (I.lo : ℝ) * (J.lo : ℝ) := by
    have h : pmin ≤ I.lo * J.lo :=
      (min_le_left (min p1 p2) (min p3 p4)).trans (min_le_left p1 p2)
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp2_min : (pmin : ℝ) ≤ (I.lo : ℝ) * (J.hi : ℝ) := by
    have h : pmin ≤ I.lo * J.hi :=
      (min_le_left (min p1 p2) (min p3 p4)).trans (min_le_right p1 p2)
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp3_min : (pmin : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) := by
    have h : pmin ≤ I.hi * J.lo :=
      (min_le_right (min p1 p2) (min p3 p4)).trans (min_le_left p3 p4)
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp4_min : (pmin : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) := by
    have h : pmin ≤ I.hi * J.hi :=
      (min_le_right (min p1 p2) (min p3 p4)).trans (min_le_right p3 p4)
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp1_max : (I.lo : ℝ) * (J.lo : ℝ) ≤ (pmax : ℝ) := by
    have h : I.lo * J.lo ≤ pmax :=
      (le_max_left p1 p2).trans (le_max_left (max p1 p2) (max p3 p4))
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp2_max : (I.lo : ℝ) * (J.hi : ℝ) ≤ (pmax : ℝ) := by
    have h : I.lo * J.hi ≤ pmax :=
      (le_max_right p1 p2).trans (le_max_left (max p1 p2) (max p3 p4))
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp3_max : (I.hi : ℝ) * (J.lo : ℝ) ≤ (pmax : ℝ) := by
    have h : I.hi * J.lo ≤ pmax :=
      (le_max_left p3 p4).trans (le_max_right (max p1 p2) (max p3 p4))
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hp4_max : (I.hi : ℝ) * (J.hi : ℝ) ≤ (pmax : ℝ) := by
    have h : I.hi * J.hi ≤ pmax :=
      (le_max_right p3 p4).trans (le_max_right (max p1 p2) (max p3 p4))
    rw [← Int.cast_mul]
    exact Int.cast_le.mpr h
  have hmin_mul : (pmin : ℝ) ≤ (x * (Q_den : ℝ)) * (y * (Q_den : ℝ)) :=
    le_mul_of_mem_interval hp1_min hp2_min hp3_min hp4_min ha hb
  have hmax_mul : (x * (Q_den : ℝ)) * (y * (Q_den : ℝ)) ≤ (pmax : ℝ) :=
    mul_le_of_mem_interval hp1_max hp2_max hp3_max hp4_max ha hb
  constructor
  · change (floorDiv pmin Q_den : ℝ) / (Q_den : ℝ) ≤ x * y
    rw [div_le_iff₀ Q_den_pos]
    refine le_of_mul_le_mul_right ?_ Q_den_pos
    have hfloor : (floorDiv pmin Q_den : ℝ) * (Q_den : ℝ) ≤ (pmin : ℝ) := by
      simpa only [Int.cast_natCast] using floorDiv_sound pmin Q_den Q_den_pos_int
    calc (floorDiv pmin Q_den : ℝ) * (Q_den : ℝ)
        ≤ (pmin : ℝ) := hfloor
      _ ≤ (x * (Q_den : ℝ)) * (y * (Q_den : ℝ)) := hmin_mul
      _ = (x * y * (Q_den : ℝ)) * (Q_den : ℝ) := by ring
  · change x * y ≤ (ceilDiv pmax Q_den : ℝ) / (Q_den : ℝ)
    rw [le_div_iff₀ Q_den_pos]
    refine le_of_mul_le_mul_right ?_ Q_den_pos
    have hceil : (pmax : ℝ) ≤ (ceilDiv pmax Q_den : ℝ) * (Q_den : ℝ) := by
      simpa only [Int.cast_natCast] using ceilDiv_sound pmax Q_den Q_den_pos_int
    calc (x * y * (Q_den : ℝ)) * (Q_den : ℝ)
        = (x * (Q_den : ℝ)) * (y * (Q_den : ℝ)) := by ring
      _ ≤ (pmax : ℝ) := hmax_mul
      _ ≤ (ceilDiv pmax Q_den : ℝ) * (Q_den : ℝ) := hceil

/-- Outward-rounded interval division by a strictly positive interval (`0 < J.lo`). -/
def divPos (I J : Interval) : Interval :=
  let lo1 := floorDiv (I.lo * Q_den) J.lo
  let lo2 := floorDiv (I.lo * Q_den) J.hi
  let hi1 := ceilDiv (I.hi * Q_den) J.lo
  let hi2 := ceilDiv (I.hi * Q_den) J.hi
  { lo := min lo1 lo2, hi := max hi1 hi2 }

lemma divPos_sound {I J : Interval} {x y : ℝ}
    (hJ : 0 < J.lo) (hx : Contains I x) (hy : Contains J y) :
    Contains (divPos I J) (x / y) := by
  have hJloR : (0 : ℝ) < (J.lo : ℝ) := Int.cast_pos.mpr hJ
  have ha1 : (I.lo : ℝ) ≤ x * (Q_den : ℝ) := (div_le_iff₀ Q_den_pos).mp hx.1
  have ha2 : x * (Q_den : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ Q_den_pos).mp hx.2
  have hb1 : (J.lo : ℝ) ≤ y * (Q_den : ℝ) := (div_le_iff₀ Q_den_pos).mp hy.1
  have hb2 : y * (Q_den : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ Q_den_pos).mp hy.2
  have hyQR : 0 < y * (Q_den : ℝ) := hJloR.trans_le hb1
  have hJhiR : (0 : ℝ) < (J.hi : ℝ) := hyQR.trans_le hb2
  have hJhi : 0 < J.hi := Int.cast_pos.mp hJhiR
  have hxy_eq : x / y = (x * (Q_den : ℝ)) / (y * (Q_den : ℝ)) :=
    (mul_div_mul_right x y Q_den_ne_zero).symm
  have hlo1 : (floorDiv (I.lo * Q_den) J.lo : ℝ) / (Q_den : ℝ) ≤ (I.lo : ℝ) / (J.lo : ℝ) := by
    rw [div_le_div_iff₀ Q_den_pos hJloR]
    simpa only [Int.cast_mul, Int.cast_natCast] using floorDiv_sound (I.lo * Q_den) J.lo hJ
  have hlo2 : (floorDiv (I.lo * Q_den) J.hi : ℝ) / (Q_den : ℝ) ≤ (I.lo : ℝ) / (J.hi : ℝ) := by
    rw [div_le_div_iff₀ Q_den_pos hJhiR]
    simpa only [Int.cast_mul, Int.cast_natCast] using floorDiv_sound (I.lo * Q_den) J.hi hJhi
  have hhi1 : (I.hi : ℝ) / (J.lo : ℝ) ≤ (ceilDiv (I.hi * Q_den) J.lo : ℝ) / (Q_den : ℝ) := by
    rw [div_le_div_iff₀ hJloR Q_den_pos]
    simpa only [Int.cast_mul, Int.cast_natCast] using ceilDiv_sound (I.hi * Q_den) J.lo hJ
  have hhi2 : (I.hi : ℝ) / (J.hi : ℝ) ≤ (ceilDiv (I.hi * Q_den) J.hi : ℝ) / (Q_den : ℝ) := by
    rw [div_le_div_iff₀ hJhiR Q_den_pos]
    simpa only [Int.cast_mul, Int.cast_natCast] using ceilDiv_sound (I.hi * Q_den) J.hi hJhi
  constructor
  · change ((min (floorDiv (I.lo * Q_den) J.lo) (floorDiv (I.lo * Q_den) J.hi) : ℤ) : ℝ) /
        (Q_den : ℝ) ≤ x / y
    rw [hxy_eq]
    have hnum : (I.lo : ℝ) / (y * (Q_den : ℝ)) ≤ (x * (Q_den : ℝ)) / (y * (Q_den : ℝ)) :=
      div_le_div_of_nonneg_right ha1 hyQR.le
    rcases le_total (0 : ℝ) (I.lo : ℝ) with hIlo | hIlo
    · have hden : (I.lo : ℝ) / (J.hi : ℝ) ≤ (I.lo : ℝ) / (y * (Q_den : ℝ)) := by
        rw [div_le_div_iff₀ hJhiR hyQR]
        exact mul_le_mul_of_nonneg_left hb2 hIlo
      have hmin : ((min (floorDiv (I.lo * Q_den) J.lo) (floorDiv (I.lo * Q_den) J.hi) : ℤ) : ℝ) /
          (Q_den : ℝ) ≤ (floorDiv (I.lo * Q_den) J.hi : ℝ) / (Q_den : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_right _ _)) Q_den_pos.le
      exact hmin.trans (hlo2.trans (hden.trans hnum))
    · have hden : (I.lo : ℝ) / (J.lo : ℝ) ≤ (I.lo : ℝ) / (y * (Q_den : ℝ)) := by
        rw [div_le_div_iff₀ hJloR hyQR]
        exact mul_le_mul_of_nonpos_left hb1 hIlo
      have hmin : ((min (floorDiv (I.lo * Q_den) J.lo) (floorDiv (I.lo * Q_den) J.hi) : ℤ) : ℝ) /
          (Q_den : ℝ) ≤ (floorDiv (I.lo * Q_den) J.lo : ℝ) / (Q_den : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (min_le_left _ _)) Q_den_pos.le
      exact hmin.trans (hlo1.trans (hden.trans hnum))
  · change x / y ≤
        ((max (ceilDiv (I.hi * Q_den) J.lo) (ceilDiv (I.hi * Q_den) J.hi) : ℤ) : ℝ) /
          (Q_den : ℝ)
    rw [hxy_eq]
    have hnum : (x * (Q_den : ℝ)) / (y * (Q_den : ℝ)) ≤ (I.hi : ℝ) / (y * (Q_den : ℝ)) :=
      div_le_div_of_nonneg_right ha2 hyQR.le
    rcases le_total (0 : ℝ) (I.hi : ℝ) with hIhi | hIhi
    · have hden : (I.hi : ℝ) / (y * (Q_den : ℝ)) ≤ (I.hi : ℝ) / (J.lo : ℝ) := by
        rw [div_le_div_iff₀ hyQR hJloR]
        exact mul_le_mul_of_nonneg_left hb1 hIhi
      have hmax : (ceilDiv (I.hi * Q_den) J.lo : ℝ) / (Q_den : ℝ) ≤
          ((max (ceilDiv (I.hi * Q_den) J.lo) (ceilDiv (I.hi * Q_den) J.hi) : ℤ) : ℝ) /
            (Q_den : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_left _ _)) Q_den_pos.le
      exact hnum.trans (hden.trans (hhi1.trans hmax))
    · have hden : (I.hi : ℝ) / (y * (Q_den : ℝ)) ≤ (I.hi : ℝ) / (J.hi : ℝ) := by
        rw [div_le_div_iff₀ hyQR hJhiR]
        exact mul_le_mul_of_nonpos_left hb2 hIhi
      have hmax : (ceilDiv (I.hi * Q_den) J.hi : ℝ) / (Q_den : ℝ) ≤
          ((max (ceilDiv (I.hi * Q_den) J.lo) (ceilDiv (I.hi * Q_den) J.hi) : ℤ) : ℝ) /
            (Q_den : ℝ) :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (le_max_right _ _)) Q_den_pos.le
      exact hnum.trans (hden.trans (hhi2.trans hmax))

/-- Outward-rounded interval square root (sound when `0 ≤ I.lo`). -/
def sqrt (I : Interval) : Interval :=
  { lo := (Nat.sqrt (I.lo.toNat * Q_den) : ℤ)
    hi := (Nat.sqrt (I.hi.toNat * Q_den) + 1 : ℤ) }

private lemma sqrt_toNat_mul_div {z : ℤ} (hz : 0 ≤ z) :
    Real.sqrt ((z.toNat * Q_den : ℕ) : ℝ) / (Q_den : ℝ) =
      Real.sqrt ((z : ℝ) / (Q_den : ℝ)) := by
  have hz_nat : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
    have h1 := congrArg (fun k : ℤ => (k : ℝ)) (Int.toNat_of_nonneg hz)
    simpa only [Int.cast_natCast] using h1
  have hzR : (0 : ℝ) ≤ (z : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hz
  have hzdiv : 0 ≤ (z : ℝ) / (Q_den : ℝ) := div_nonneg hzR Q_den_pos.le
  have hmul : ((z.toNat * Q_den : ℕ) : ℝ) =
      ((z : ℝ) / (Q_den : ℝ)) * ((Q_den : ℝ) * (Q_den : ℝ)) := by
    rw [Nat.cast_mul, hz_nat, ← mul_assoc, div_mul_cancel₀ _ Q_den_ne_zero]
  rw [hmul, Real.sqrt_mul hzdiv, Real.sqrt_mul_self Q_den_pos.le,
    mul_div_cancel_right₀ _ Q_den_ne_zero]

lemma sqrt_sound {I : Interval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hx : Contains I x) :
    Contains (sqrt I) (Real.sqrt x) := by
  have hloR : (0 : ℝ) ≤ (I.lo : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hlo
  have hx_nonneg : 0 ≤ x := (div_nonneg hloR Q_den_pos.le).trans hx.1
  have hhi_div : 0 ≤ (I.hi : ℝ) / (Q_den : ℝ) := hx_nonneg.trans hx.2
  have hhiR : (0 : ℝ) ≤ (I.hi : ℝ) := by
    have hmul : 0 ≤ ((I.hi : ℝ) / (Q_den : ℝ)) * (Q_den : ℝ) :=
      mul_nonneg hhi_div Q_den_pos.le
    rwa [div_mul_cancel₀ _ Q_den_ne_zero] at hmul
  have hhi : 0 ≤ I.hi := by
    rw [← Int.cast_zero] at hhiR
    exact Int.cast_le.mp hhiR
  constructor
  · dsimp [sqrt]
    rw [Int.cast_natCast]
    calc ((Nat.sqrt (I.lo.toNat * Q_den) : ℕ) : ℝ) / (Q_den : ℝ)
        ≤ Real.sqrt ((I.lo.toNat * Q_den : ℕ) : ℝ) / (Q_den : ℝ) :=
          div_le_div_of_nonneg_right Real.nat_sqrt_le_real_sqrt Q_den_pos.le
      _ = Real.sqrt ((I.lo : ℝ) / (Q_den : ℝ)) := sqrt_toNat_mul_div hlo
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  · have hcast : ((sqrt I).hi : ℝ) = ((Nat.sqrt (I.hi.toNat * Q_den) : ℕ) : ℝ) + 1 := by
      simp [sqrt]
    rw [hcast]
    calc Real.sqrt x
        ≤ Real.sqrt ((I.hi : ℝ) / (Q_den : ℝ)) := Real.sqrt_le_sqrt hx.2
      _ = Real.sqrt ((I.hi.toNat * Q_den : ℕ) : ℝ) / (Q_den : ℝ) :=
          (sqrt_toNat_mul_div hhi).symm
      _ ≤ (((Nat.sqrt (I.hi.toNat * Q_den) : ℕ) : ℝ) + 1) / (Q_den : ℝ) :=
          div_le_div_of_nonneg_right Real.real_sqrt_le_nat_sqrt_succ Q_den_pos.le

/-- Interval hull containing both `I` and `J`. -/
def hull (I J : Interval) : Interval :=
  { lo := min I.lo J.lo, hi := max I.hi J.hi }

/-- Symmetrically widen an interval by `r` grid units. -/
def widen (I : Interval) (r : ℕ) : Interval :=
  { lo := I.lo - r, hi := I.hi + r }

lemma widen_sound {I : Interval} {x : ℝ} {r : ℕ} (hx : Contains I x) :
    Contains (widen I r) x := by
  have hr : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
  constructor
  · have h1 : (widen I r).lo ≤ I.lo := by dsimp [widen]; linarith
    exact (div_le_div_of_nonneg_right (Int.cast_le.mpr h1) Q_den_pos.le).trans hx.1
  · have h2 : I.hi ≤ (widen I r).hi := by dsimp [widen]; linarith
    exact hx.2.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h2) Q_den_pos.le)

lemma contains_nonneg_of_lo_nonneg {I : Interval} {x : ℝ}
    (hlo : 0 ≤ I.lo) (hx : Contains I x) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.lo : ℝ) := by
    rw [← Int.cast_zero]
    exact Int.cast_le.mpr hlo
  have h2 : (0 : ℝ) ≤ (I.lo : ℝ) / (Q_den : ℝ) := div_nonneg h1 Q_den_pos.le
  exact h2.trans hx.1

lemma contains_pos_of_lo_pos {I : Interval} {x : ℝ}
    (hlo : 0 < I.lo) (hx : Contains I x) : 0 < x := by
  have h1 : (0 : ℝ) < (I.lo : ℝ) := Int.cast_pos.mpr hlo
  have h2 : (0 : ℝ) < (I.lo : ℝ) / (Q_den : ℝ) := div_pos h1 Q_den_pos
  exact h2.trans_le hx.1

lemma contains_neg_of_hi_neg {I : Interval} {x : ℝ}
    (hhi : I.hi < 0) (hx : Contains I x) : x < 0 := by
  have h1 : (I.hi : ℝ) < ((0 : ℤ) : ℝ) := Int.cast_lt.mpr hhi
  have h2 : (I.hi : ℝ) / (Q_den : ℝ) < 0 := by
    rw [div_lt_iff₀ Q_den_pos, zero_mul]
    simpa only [Int.cast_zero] using h1
  exact hx.2.trans_lt h2

lemma contains_lt_of_hi_lt_lo {I J : Interval} {x y : ℝ}
    (hlt : I.hi < J.lo) (hx : Contains I x) (hy : Contains J y) : x < y := by
  have h1 : (I.hi : ℝ) < (J.lo : ℝ) := Int.cast_lt.mpr hlt
  have h2 : (I.hi : ℝ) / (Q_den : ℝ) < (J.lo : ℝ) / (Q_den : ℝ) :=
    div_lt_div_of_pos_right h1 Q_den_pos
  exact hx.2.trans_lt (h2.trans_le hy.1)

lemma contains_le_of_hi_le_lo {I J : Interval} {x y : ℝ}
    (hle : I.hi ≤ J.lo) (hx : Contains I x) (hy : Contains J y) : x ≤ y := by
  have h1 : (I.hi : ℝ) ≤ (J.lo : ℝ) := Int.cast_le.mpr hle
  have h2 : (I.hi : ℝ) / (Q_den : ℝ) ≤ (J.lo : ℝ) / (Q_den : ℝ) :=
    div_le_div_of_nonneg_right h1 Q_den_pos.le
  exact hx.2.trans (h2.trans hy.1)

lemma contains_of_le_of_le {I J : Interval} {x : ℝ}
    (hlo : I.lo ≤ J.lo) (hhi : J.hi ≤ I.hi) (hx : Contains J x) : Contains I x := by
  constructor
  · have h1 : (I.lo : ℝ) / (Q_den : ℝ) ≤ (J.lo : ℝ) / (Q_den : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hlo) Q_den_pos.le
    exact h1.trans hx.1
  · have h2 : (J.hi : ℝ) / (Q_den : ℝ) ≤ (I.hi : ℝ) / (Q_den : ℝ) :=
      div_le_div_of_nonneg_right (Int.cast_le.mpr hhi) Q_den_pos.le
    exact hx.2.trans h2

lemma contains_hull_left {I J : Interval} {x : ℝ} (hx : Contains I x) :
    Contains (hull I J) x :=
  contains_of_le_of_le (min_le_left I.lo J.lo) (le_max_left I.hi J.hi) hx

lemma contains_hull_right {I J : Interval} {x : ℝ} (hx : Contains J x) :
    Contains (hull I J) x :=
  contains_of_le_of_le (min_le_right I.lo J.lo) (le_max_right I.hi J.hi) hx

end KomlosConjecture.Numeric.Interval

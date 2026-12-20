import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KomlosConjecture.Analysis.LogConcave

def LogConcaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Set E) (f : E → ℝ) : Prop :=
  (∀ x ∈ S, 0 ≤ f x) ∧
  ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 < t → t < 1 → f ((1 - t) • x + t • y) ≥ (f x) ^ (1 - t) * (f y) ^ t

set_option linter.dupNamespace false in
def LogConcave {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 → f ((1 - t) • x + t • y) ≥ (f x) ^ (1 - t) * (f y) ^ t

lemma logConcave_iff_univ {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    LogConcave f ↔ LogConcaveOn Set.univ f := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x _ => h1 x, fun x _ y _ t ht0 ht1 => h2 x y t ht0 ht1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x => h1 x (Set.mem_univ x),
      fun x y t ht0 ht1 => h2 x (Set.mem_univ x) y (Set.mem_univ y) t ht0 ht1⟩

lemma logConcave_mono_set {E : Type*} [AddCommMonoid E] [Module ℝ E] {S T : Set E} {f : E → ℝ}
    (hST : S ⊆ T) (hf : LogConcaveOn T f) : LogConcaveOn S f :=
  ⟨fun x hx => hf.1 x (hST hx), fun x hx y hy t ht0 ht1 => hf.2 x (hST hx) y (hST hy) t ht0 ht1⟩

lemma logConcave_zero {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    LogConcave (fun _ : E => (0 : ℝ)) := by
  refine ⟨fun _ => le_rfl, fun _ _ t ht0 ht1 => ?_⟩
  have h1t : 1 - t ≠ 0 := ne_of_gt (by linarith)
  rw [Real.zero_rpow h1t, Real.zero_rpow (ne_of_gt ht0), mul_zero]

lemma logConcave_const {E : Type*} [AddCommMonoid E] [Module ℝ E] {c : ℝ} (hc : 0 ≤ c) :
    LogConcave (fun _ : E => c) := by
  refine ⟨fun _ => hc, fun _ _ t _ _ => ?_⟩
  have hsum : (1 - t) + t ≠ 0 := by
    rw [sub_add_cancel]
    exact one_ne_zero
  rw [← Real.rpow_add' hc hsum, sub_add_cancel, Real.rpow_one]

lemma logConcave_smul {E : Type*} [AddCommMonoid E] [Module ℝ E] {c : ℝ} (hc : 0 ≤ c)
    {f : E → ℝ} (hf : LogConcave f) : LogConcave (fun x => c * f x) := by
  refine ⟨fun x => mul_nonneg hc (hf.1 x), fun x y t ht0 ht1 => ?_⟩
  rw [Real.mul_rpow hc (hf.1 x), Real.mul_rpow hc (hf.1 y)]
  have hc_pow : c ^ (1 - t) * c ^ t = c := by
    have hsum : (1 - t) + t ≠ 0 := by
      rw [sub_add_cancel]
      exact one_ne_zero
    rw [← Real.rpow_add' hc hsum, sub_add_cancel, Real.rpow_one]
  calc
    c ^ (1 - t) * (f x) ^ (1 - t) * (c ^ t * (f y) ^ t)
      = (c ^ (1 - t) * c ^ t) * ((f x) ^ (1 - t) * (f y) ^ t) := by ring
    _ = c * ((f x) ^ (1 - t) * (f y) ^ t) := by rw [hc_pow]
    _ ≤ c * f ((1 - t) • x + t • y) := mul_le_mul_of_nonneg_left (hf.2 x y t ht0 ht1) hc

lemma logConcave_mul {E : Type*} [AddCommMonoid E] [Module ℝ E] {f g : E → ℝ}
    (hf : LogConcave f) (hg : LogConcave g) : LogConcave (fun x => f x * g x) := by
  refine ⟨fun x => mul_nonneg (hf.1 x) (hg.1 x), fun x y t ht0 ht1 => ?_⟩
  rw [Real.mul_rpow (hf.1 x) (hg.1 x), Real.mul_rpow (hf.1 y) (hg.1 y)]
  calc
    (f x) ^ (1 - t) * (g x) ^ (1 - t) * ((f y) ^ t * (g y) ^ t)
      = ((f x) ^ (1 - t) * (f y) ^ t) * ((g x) ^ (1 - t) * (g y) ^ t) := by ring
    _ ≤ f ((1 - t) • x + t • y) * g ((1 - t) • x + t • y) := by
        apply mul_le_mul (hf.2 x y t ht0 ht1) (hg.2 x y t ht0 ht1)
        · exact mul_nonneg (Real.rpow_nonneg (hg.1 x) _) (Real.rpow_nonneg (hg.1 y) _)
        · exact hf.1 _

lemma logConcaveOn_mul {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E} {f g : E → ℝ}
    (hf : LogConcaveOn S f) (hg : LogConcaveOn S g) : LogConcaveOn S (fun x => f x * g x) := by
  refine ⟨fun x hx => mul_nonneg (hf.1 x hx) (hg.1 x hx), fun x hx y hy t ht0 ht1 => ?_⟩
  rw [Real.mul_rpow (hf.1 x hx) (hg.1 x hx), Real.mul_rpow (hf.1 y hy) (hg.1 y hy)]
  calc
    (f x) ^ (1 - t) * (g x) ^ (1 - t) * ((f y) ^ t * (g y) ^ t)
      = ((f x) ^ (1 - t) * (f y) ^ t) * ((g x) ^ (1 - t) * (g y) ^ t) := by ring
    _ ≤ f ((1 - t) • x + t • y) * g ((1 - t) • x + t • y) := by
        apply mul_le_mul (hf.2 x hx y hy t ht0 ht1) (hg.2 x hx y hy t ht0 ht1)
        · exact mul_nonneg (Real.rpow_nonneg (hg.1 x hx) _) (Real.rpow_nonneg (hg.1 y hy) _)
        · exact le_trans
            (mul_nonneg (Real.rpow_nonneg (hf.1 x hx) _) (Real.rpow_nonneg (hf.1 y hy) _))
            (hf.2 x hx y hy t ht0 ht1)

lemma logConcave_comp_linear {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] (L : E →ₗ[ℝ] F) {f : F → ℝ} (hf : LogConcave f) :
    LogConcave (fun x => f (L x)) := by
  refine ⟨fun x => hf.1 (L x), fun x y t ht0 ht1 => ?_⟩
  dsimp only
  rw [L.map_add, L.map_smul, L.map_smul]
  exact hf.2 (L x) (L y) t ht0 ht1

lemma logConcave_comp_add {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E)
    {f : E → ℝ} (hf : LogConcave f) : LogConcave (fun x => f (x + v)) := by
  refine ⟨fun x => hf.1 (x + v), fun x y t ht0 ht1 => ?_⟩
  have h_eq : (1 - t) • x + t • y + v = (1 - t) • (x + v) + t • (y + v) := by
    calc
      (1 - t) • x + t • y + v
        = (1 - t) • x + t • y + ((1 - t) + t) • v := by rw [sub_add_cancel, one_smul]
      _ = (1 - t) • x + t • y + ((1 - t) • v + t • v) := by rw [add_smul]
      _ = ((1 - t) • x + (1 - t) • v) + (t • y + t • v) := by
          rw [add_assoc, add_left_comm (t • y) ((1 - t) • v), ← add_assoc]
      _ = (1 - t) • (x + v) + t • (y + v) := by rw [← smul_add, ← smul_add]
  dsimp only
  rw [h_eq]
  exact hf.2 (x + v) (y + v) t ht0 ht1

lemma logConcave_comp_ray {E : Type*} [AddCommMonoid E] [Module ℝ E] (y w : E)
    {f : E → ℝ} (hf : LogConcave f) : LogConcave (fun s : ℝ => f (y + s • w)) := by
  refine ⟨fun s => hf.1 (y + s • w), fun s₁ s₂ t ht0 ht1 => ?_⟩
  have h_eq : y + ((1 - t) • s₁ + t • s₂) • w = (1 - t) • (y + s₁ • w) + t • (y + s₂ • w) := by
    calc
      y + ((1 - t) • s₁ + t • s₂) • w
        = ((1 - t) + t) • y + ((1 - t) * s₁ + t * s₂) • w := by
          rw [sub_add_cancel, one_smul, smul_eq_mul, smul_eq_mul]
      _ = ((1 - t) • y + t • y) + (((1 - t) * s₁) • w + (t * s₂) • w) := by
          rw [add_smul, add_smul]
      _ = ((1 - t) • y + ((1 - t) * s₁) • w) + (t • y + (t * s₂) • w) := by
          rw [add_assoc ((1 - t) • y), add_left_comm (t • y) (((1 - t) * s₁) • w), ← add_assoc]
      _ = (1 - t) • (y + s₁ • w) + t • (y + s₂ • w) := by
          rw [← smul_smul, ← smul_smul, ← smul_add, ← smul_add]
  dsimp only
  rw [h_eq]
  exact hf.2 (y + s₁ • w) (y + s₂ • w) t ht0 ht1

lemma logConcave_exp_affine (a b : ℝ) : LogConcave (fun s : ℝ => Real.exp (a * s + b)) := by
  refine ⟨fun _ => Real.exp_nonneg _, fun s₁ s₂ t _ _ => ?_⟩
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, smul_eq_mul, smul_eq_mul]
  rw [show (a * s₁ + b) * (1 - t) + (a * s₂ + b) * t = a * ((1 - t) * s₁ + t * s₂) + b by ring]

lemma logConcave_exp_neg_abs {r : ℝ} (hr : 0 ≤ r) :
    LogConcave (fun s : ℝ => Real.exp (-r * |s|)) := by
  refine ⟨fun _ => Real.exp_nonneg _, fun s₁ s₂ t ht0 ht1 => ?_⟩
  dsimp only
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, smul_eq_mul, smul_eq_mul]
  apply Real.exp_le_exp.mpr
  have h1 : |(1 - t) * s₁ + t * s₂| ≤ (1 - t) * |s₁| + t * |s₂| := by
    calc
      |(1 - t) * s₁ + t * s₂| ≤ |(1 - t) * s₁| + |t * s₂| := abs_add_le _ _
      _ = |1 - t| * |s₁| + |t| * |s₂| := by rw [abs_mul, abs_mul]
      _ = (1 - t) * |s₁| + t * |s₂| := by
          rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0.le]
  have h2 : -(r * ((1 - t) * |s₁| + t * |s₂|)) ≤ -(r * |(1 - t) * s₁ + t * s₂|) :=
    neg_le_neg (mul_le_mul_of_nonneg_left h1 hr)
  calc
    (-r * |s₁|) * (1 - t) + (-r * |s₂|) * t
      = -(r * ((1 - t) * |s₁| + t * |s₂|)) := by ring
    _ ≤ -(r * |(1 - t) * s₁ + t * s₂|) := h2
    _ = -r * |(1 - t) * s₁ + t * s₂| := by ring

lemma logConcaveOn_iInf {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Nonempty ι]
    {S : Set E} {g : ι → E → ℝ} (hg : ∀ i, LogConcaveOn S (g i)) :
    LogConcaveOn S (fun x => ⨅ i, g i x) := by
  refine ⟨fun x hx => le_ciInf fun i => (hg i).1 x hx, fun x hx y hy t ht0 ht1 => ?_⟩
  have hbdd_x : BddBelow (Set.range fun i => g i x) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (hg i).1 x hx⟩
  have hbdd_y : BddBelow (Set.range fun i => g i y) :=
    ⟨0, by rintro _ ⟨i, rfl⟩; exact (hg i).1 y hy⟩
  have hix_nonneg : 0 ≤ ⨅ i, g i x := le_ciInf fun i => (hg i).1 x hx
  have hiy_nonneg : 0 ≤ ⨅ i, g i y := le_ciInf fun i => (hg i).1 y hy
  refine le_ciInf fun j => ?_
  calc
    (⨅ i, g i x) ^ (1 - t) * (⨅ i, g i y) ^ t
      ≤ (g j x) ^ (1 - t) * (g j y) ^ t := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow hix_nonneg (ciInf_le hbdd_x j) (by linarith)
        · exact Real.rpow_le_rpow hiy_nonneg (ciInf_le hbdd_y j) ht0.le
        · exact Real.rpow_nonneg hiy_nonneg _
        · exact Real.rpow_nonneg ((hg j).1 x hx) _
    _ ≤ g j ((1 - t) • x + t • y) := (hg j).2 x hx y hy t ht0 ht1

lemma logConcave_iInf {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*} [Nonempty ι]
    {g : ι → E → ℝ} (hg : ∀ i, LogConcave (g i)) : LogConcave (fun x => ⨅ i, g i x) :=
  logConcave_iff_univ.2 (logConcaveOn_iInf fun i => logConcave_iff_univ.1 (hg i))

lemma logConcave_tendsto {E : Type*} [AddCommMonoid E] [Module ℝ E] {ι : Type*}
    {l : Filter ι} [l.NeBot] {g : ι → E → ℝ} {f : E → ℝ}
    (hg : ∀ i, LogConcave (g i))
    (hlim : ∀ x, Filter.Tendsto (fun i => g i x) l (nhds (f x))) :
    LogConcave f := by
  refine ⟨fun x => ge_of_tendsto' (hlim x) fun i => (hg i).1 x, fun x y t ht0 ht1 => ?_⟩
  have hx_pow : Filter.Tendsto (fun i => (g i x) ^ (1 - t)) l (nhds ((f x) ^ (1 - t))) :=
    (hlim x).rpow_const (p := 1 - t) (Or.inr (by linarith))
  have hy_pow : Filter.Tendsto (fun i => (g i y) ^ t) l (nhds ((f y) ^ t)) :=
    (hlim y).rpow_const (p := t) (Or.inr ht0.le)
  exact le_of_tendsto_of_tendsto' (hx_pow.mul hy_pow) (hlim ((1 - t) • x + t • y))
    fun i => (hg i).2 x y t ht0 ht1

lemma logConcave_convex_pos {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : LogConcave f) : Convex ℝ {x : E | 0 < f x} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hb1 : b < 1 := by linarith
  have ha_eq : a = 1 - b := by linarith
  rw [ha_eq]
  have hpos : 0 < (f x) ^ (1 - b) * (f y) ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx (1 - b)) (Real.rpow_pos_of_pos hy b)
  exact lt_of_lt_of_le hpos (hf.2 x y b hb hb1)

lemma logConcaveOn_quasiconcave {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E} {f : E → ℝ}
    (hf : LogConcaveOn S f) {x y : E} (hx : x ∈ S) (hy : y ∈ S) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : f ((1 - t) • x + t • y) ≥ min (f x) (f y) := by
  rcases ht0.eq_or_lt with rfl | ht0_pos
  · rw [sub_zero, one_smul, zero_smul, add_zero]
    exact min_le_left _ _
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · rw [sub_self, zero_smul, one_smul, zero_add]
    exact min_le_right _ _
  have hm : 0 ≤ min (f x) (f y) := le_min (hf.1 x hx) (hf.1 y hy)
  have hsum : (1 - t) + t ≠ 0 := by
    rw [sub_add_cancel]
    exact one_ne_zero
  calc
    min (f x) (f y)
      = (min (f x) (f y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ = (min (f x) (f y)) ^ ((1 - t) + t) := by rw [sub_add_cancel]
    _ = (min (f x) (f y)) ^ (1 - t) * (min (f x) (f y)) ^ t :=
        Real.rpow_add' hm hsum
    _ ≤ (f x) ^ (1 - t) * (f y) ^ t := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow hm (min_le_left _ _) (by linarith)
        · exact Real.rpow_le_rpow hm (min_le_right _ _) ht0_pos.le
        · exact Real.rpow_nonneg hm _
        · exact Real.rpow_nonneg (hf.1 x hx) _
    _ ≤ f ((1 - t) • x + t • y) := hf.2 x hx y hy t ht0_pos ht1_lt

end KomlosConjecture.Analysis.LogConcave

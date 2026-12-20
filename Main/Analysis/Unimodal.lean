import Main.Analysis.LogConcave
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace KomlosConjecture.Analysis.Unimodal

open KomlosConjecture.Analysis.LogConcave

def QuasiconcaveOnFin (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k ≤ N → min (b i) (b k) ≤ b j

def UnimodalOnFin (N : ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ m ≤ N, (∀ k < m, b k ≤ b (k + 1)) ∧ (∀ k, m ≤ k → k < N → b (k + 1) ≤ b k)

lemma quasiconcaveOnFin_imp_unimodal {N : ℕ} {b : ℕ → ℝ} (hb : QuasiconcaveOnFin N b) :
    UnimodalOnFin N b := by
  obtain ⟨m, hm_mem, hm_max⟩ :=
    Finset.exists_max_image (Finset.range (N + 1)) b Finset.nonempty_range_add_one
  have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
  have hb_max : ∀ k ≤ N, b k ≤ b m := fun k hk =>
    hm_max k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨m, hm_le, ?_, ?_⟩
  · intro k hk
    have h_min : b k ≤ min (b k) (b m) := le_min le_rfl (hb_max k (by omega))
    exact le_trans h_min (hb k (k + 1) m (Nat.le_succ k) (Nat.succ_le_of_lt hk) hm_le)
  · intro k hmk hkN
    have h_min : b (k + 1) ≤ min (b m) (b (k + 1)) :=
      le_min (hb_max (k + 1) (Nat.succ_le_of_lt hkN)) le_rfl
    exact le_trans h_min (hb m k (k + 1) hmk (Nat.le_succ k) (Nat.succ_le_of_lt hkN))

set_option linter.unusedVariables false in
lemma logConcaveOn_quasiconcaveOnFin {S : Set ℝ} (hS : Convex ℝ S) {g : ℝ → ℝ}
    (hg : LogConcaveOn S g) {N : ℕ} {a : ℕ → ℝ} (ha_mem : ∀ k ≤ N, a k ∈ S)
    (ha_mono : ∀ i j, i ≤ j → j ≤ N → a i ≤ a j) :
    QuasiconcaveOnFin N (fun k => g (a k)) := by
  intro i j k hij hjk hkN
  dsimp only
  have hai_mem : a i ∈ S := ha_mem i (le_trans hij (le_trans hjk hkN))
  have hak_mem : a k ∈ S := ha_mem k hkN
  have haij : a i ≤ a j := ha_mono i j hij (le_trans hjk hkN)
  have hajk : a j ≤ a k := ha_mono j k hjk hkN
  have haik : a i ≤ a k := le_trans haij hajk
  rcases haik.eq_or_lt with h_eq | h_lt
  · have hji : a j = a i := by linarith
    rw [hji]
    exact min_le_left _ _
  · let t : ℝ := (a j - a i) / (a k - a i)
    have hden_pos : 0 < a k - a i := sub_pos.mpr h_lt
    have hden_ne : a k - a i ≠ 0 := hden_pos.ne'
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr haij) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    have ht_mul : t * a k - t * a i = a j - a i := by
      rw [← mul_sub]
      exact div_mul_cancel₀ (a j - a i) hden_ne
    have h_comb : (1 - t) • a i + t • a k = a j := by
      rw [smul_eq_mul, smul_eq_mul, sub_mul, one_mul]
      linarith
    have hq := logConcaveOn_quasiconcave hg hai_mem hak_mem ht0 ht1
    rw [h_comb] at hq
    exact hq

private lemma unimodal_le_left {b : ℕ → ℝ} {m : ℕ} (h_inc : ∀ k < m, b k ≤ b (k + 1)) :
    ∀ j ≤ m, ∀ i ≤ j, b i ≤ b j := by
  intro j
  induction j with
  | zero =>
      intro _ i hi
      have hi0 : i = 0 := by omega
      rw [hi0]
  | succ j ih =>
      intro hjm i hi
      by_cases hij : i = j + 1
      · rw [hij]
      · exact le_trans (ih (by omega) i (by omega)) (h_inc j (by omega))

private lemma unimodal_le_right {N : ℕ} {b : ℕ → ℝ} {m : ℕ}
    (h_dec : ∀ k, m ≤ k → k < N → b (k + 1) ≤ b k) :
    ∀ j ≤ N, ∀ i, m ≤ i → i ≤ j → b j ≤ b i := by
  intro j
  induction j with
  | zero =>
      intro _ i hmi hij
      have hi0 : i = 0 := by omega
      rw [hi0]
  | succ j ih =>
      intro hjN i hmi hij
      by_cases hij_eq : i = j + 1
      · rw [hij_eq]
      · exact le_trans (h_dec j (by omega) (by omega)) (ih (by omega) i hmi (by omega))

private lemma unimodal_sup'_eq {N : ℕ} {b : ℕ → ℝ} {m : ℕ} (hmN : m ≤ N)
    (h_inc : ∀ k < m, b k ≤ b (k + 1))
    (h_dec : ∀ k, m ≤ k → k < N → b (k + 1) ≤ b k) :
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one b = b m := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkm : k ≤ m
    · exact unimodal_le_left h_inc m le_rfl k hkm
    · exact unimodal_le_right h_dec k hkN m (by omega) (by omega)
  · exact (Finset.range (N + 1)).le_sup' b (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN))

private lemma sum_Icc_sub_pred (b : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (b k - b (k - 1)) = b m - b 0
  | 0 => by
      have h_empty : Finset.Icc 1 0 = ∅ := by
        ext x
        simp only [Finset.mem_Icc]
        exact ⟨fun h => by omega, fun h => by simp at h⟩
      rw [h_empty, Finset.sum_empty, sub_self]
  | m + 1 => by
      have h_ins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have h_not_mem : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      rw [h_ins, Finset.sum_insert h_not_mem, sum_Icc_sub_pred b m]
      simp only [Nat.add_sub_cancel]
      linarith

lemma unimodal_telescope {N : ℕ} {b : ℕ → ℝ} (hb : UnimodalOnFin N b) :
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one b - b 0 =
      ∑ k ∈ Finset.Icc 1 N, max (b k - b (k - 1)) 0 := by
  rcases hb with ⟨m, hmN, h_inc, h_dec⟩
  have h_sup : (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one b = b m :=
    unimodal_sup'_eq hmN h_inc h_dec
  have h_union : Finset.Icc 1 N = Finset.Icc 1 m ∪ Finset.Icc (m + 1) N := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have h_disj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have h_sum1 : ∑ k ∈ Finset.Icc 1 m, max (b k - b (k - 1)) 0 = b m - b 0 := by
    calc
      ∑ k ∈ Finset.Icc 1 m, max (b k - b (k - 1)) 0
        = ∑ k ∈ Finset.Icc 1 m, (b k - b (k - 1)) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          have h_step := h_inc (k - 1) (by omega)
          rw [show k - 1 + 1 = k by omega] at h_step
          exact max_eq_left (sub_nonneg.mpr h_step)
      _ = b m - b 0 := sum_Icc_sub_pred b m
  have h_sum2 : ∑ k ∈ Finset.Icc (m + 1) N, max (b k - b (k - 1)) 0 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    have h_step := h_dec (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at h_step
    exact max_eq_right (sub_nonpos.mpr h_step)
  rw [h_sup, h_union, Finset.sum_union h_disj, h_sum1, h_sum2, add_zero]

lemma two_sided_logConcave_telescope {K : ℕ} {a : ℕ → ℝ} (ha0 : a 0 = 0)
    (ha_mono : ∀ i j, i ≤ j → j ≤ K → a i ≤ a j) {g : ℝ → ℝ}
    (hg : LogConcaveOn (Set.Icc (-a K) (a K)) g) :
    (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one (fun k => max (g (a k)) (g (-a k))) - g 0 =
      ∑ k ∈ Finset.Icc 1 K, max (g (a k) - g (a (k - 1))) 0 +
      ∑ k ∈ Finset.Icc 1 K, max (g (-a k) - g (-a (k - 1))) 0 := by
  let p : ℕ → ℝ := fun m => if m ≤ K then -a (K - m) else a (m - K)
  let c : ℕ → ℝ := fun m => g (p m)
  have ha_nonneg : ∀ k ≤ K, 0 ≤ a k := fun k hk => by
    rw [← ha0]
    exact ha_mono 0 k (Nat.zero_le k) hk
  have ha_le_K : ∀ k ≤ K, a k ≤ a K := fun k hk => ha_mono k K hk le_rfl
  have hp_neg : ∀ k ≤ K, p (K - k) = -a k := by
    intro k hk
    dsimp only [p]
    rw [ite_eq_left (Nat.sub_le K k), show K - (K - k) = k by omega]
  have hp_pos : ∀ k ≤ K, p (K + k) = a k := by
    intro k hk
    dsimp only [p]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [add_zero, ite_eq_left le_rfl, Nat.sub_self, ha0, neg_zero]
    · rw [ite_eq_right (by omega), show K + k - K = k by omega]
  have hp_mono : ∀ i j, i ≤ j → j ≤ 2 * K → p i ≤ p j := by
    intro i j hij hj2K
    dsimp only [p]
    by_cases hi : i ≤ K <;> by_cases hj : j ≤ K
    · rw [ite_eq_left hi, ite_eq_left hj]
      exact neg_le_neg (ha_mono (K - j) (K - i) (by omega) (Nat.sub_le K i))
    · rw [ite_eq_left hi, ite_eq_right hj]
      have h1 : 0 ≤ a (K - i) := ha_nonneg (K - i) (Nat.sub_le K i)
      have h2 : 0 ≤ a (j - K) := ha_nonneg (j - K) (by omega)
      linarith
    · omega
    · rw [ite_eq_right hi, ite_eq_right hj]
      exact ha_mono (i - K) (j - K) (by omega) (by omega)
  have hp_mem : ∀ m ≤ 2 * K, p m ∈ Set.Icc (-a K) (a K) := by
    intro m hm
    dsimp only [p]
    by_cases hmK : m ≤ K
    · rw [ite_eq_left hmK]
      have h1 : a (K - m) ≤ a K := ha_le_K (K - m) (Nat.sub_le K m)
      have h2 : 0 ≤ a (K - m) := ha_nonneg (K - m) (Nat.sub_le K m)
      have h3 : 0 ≤ a K := ha_nonneg K le_rfl
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right hmK]
      have h1 : 0 ≤ a (m - K) := ha_nonneg (m - K) (by omega)
      have h2 : a (m - K) ≤ a K := ha_le_K (m - K) (by omega)
      have h3 : 0 ≤ a K := ha_nonneg K le_rfl
      exact ⟨by linarith, h2⟩
  have hc_qc : QuasiconcaveOnFin (2 * K) c :=
    logConcaveOn_quasiconcaveOnFin (convex_Icc (-a K) (a K)) hg hp_mem hp_mono
  obtain ⟨m, hm2K, hc_inc, hc_dec⟩ := quasiconcaveOnFin_imp_unimodal hc_qc
  have hc_max : ∀ i ≤ 2 * K, c i ≤ c m := by
    intro i hi
    by_cases him : i ≤ m
    · exact unimodal_le_left hc_inc m le_rfl i him
    · exact unimodal_le_right hc_dec i hi m le_rfl (by omega)
  have h_lhs_sup :
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun k => max (g (a k)) (g (-a k))) = c m := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro k hk
      have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine max_le ?_ ?_
      · have h_eq : g (a k) = c (K + k) := by
          dsimp only [c]
          rw [hp_pos k hkK]
        rw [h_eq]
        exact hc_max (K + k) (by omega)
      · have h_eq : g (-a k) = c (K - k) := by
          dsimp only [c]
          rw [hp_neg k hkK]
        rw [h_eq]
        exact hc_max (K - k) (by omega)
    · by_cases hmK : m ≤ K
      · let k := K - m
        have hkK : k ≤ K := Nat.sub_le K m
        have hcm : c m = g (-a k) := by
          dsimp only [c]
          rw [← hp_neg k hkK, show K - k = m by dsimp only [k]; omega]
        rw [hcm]
        exact le_trans (le_max_right (g (a k)) (g (-a k)))
          ((Finset.range (K + 1)).le_sup' (fun j => max (g (a j)) (g (-a j)))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK)))
      · let k := m - K
        have hkK : k ≤ K := by
          dsimp only [k]
          omega
        have hcm : c m = g (a k) := by
          dsimp only [c]
          rw [← hp_pos k hkK, show K + k = m by dsimp only [k]; omega]
        rw [hcm]
        exact le_trans (le_max_left (g (a k)) (g (-a k)))
          ((Finset.range (K + 1)).le_sup' (fun j => max (g (a j)) (g (-a j)))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hkK)))
  rw [h_lhs_sup]
  rcases le_total m K with hmK | hKm
  · have h_sum_pos : ∑ k ∈ Finset.Icc 1 K, max (g (a k) - g (a (k - 1))) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have h_le : g (a k) ≤ g (a (k - 1)) := by
        have h1 := hp_pos k hk.2
        have h2 := hp_pos (k - 1) (by omega)
        have h_step := hc_dec (K + (k - 1)) (by omega) (by omega)
        change g (p (K + (k - 1) + 1)) ≤ g (p (K + (k - 1))) at h_step
        rw [show K + (k - 1) + 1 = K + k by omega, h1, h2] at h_step
        exact h_step
      exact max_eq_right (sub_nonpos.mpr h_le)
    let d : ℕ → ℝ := fun k => g (-a k)
    have hd_inc : ∀ k < K - m, d k ≤ d (k + 1) := by
      intro k hk
      have h_step := hc_dec (K - (k + 1)) (by omega) (by omega)
      change g (p (K - (k + 1) + 1)) ≤ g (p (K - (k + 1))) at h_step
      rw [show K - (k + 1) + 1 = K - k by omega, hp_neg k (by omega),
        hp_neg (k + 1) (by omega)] at h_step
      exact h_step
    have hd_dec : ∀ k, K - m ≤ k → k < K → d (k + 1) ≤ d k := by
      intro k hmk hkK
      have h_step := hc_inc (K - (k + 1)) (by omega)
      change g (p (K - (k + 1))) ≤ g (p (K - (k + 1) + 1)) at h_step
      rw [show K - (k + 1) + 1 = K - k by omega, hp_neg (k + 1) (by omega),
        hp_neg k (by omega)] at h_step
      exact h_step
    have hd_tel := unimodal_telescope (N := K) (b := d) ⟨K - m, Nat.sub_le K m, hd_inc, hd_dec⟩
    have hd_sup : (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one d = c m := by
      rw [unimodal_sup'_eq (N := K) (b := d) (m := K - m) (Nat.sub_le K m) hd_inc hd_dec]
      dsimp only [d, c]
      rw [← hp_neg (K - m) (Nat.sub_le K m), show K - (K - m) = m by omega]
    have hd0 : d 0 = g 0 := by
      dsimp only [d]
      rw [ha0, neg_zero]
    rw [hd_sup, hd0] at hd_tel
    dsimp only [d] at hd_tel
    rw [h_sum_pos, zero_add]
    exact hd_tel
  · have h_sum_neg : ∑ k ∈ Finset.Icc 1 K, max (g (-a k) - g (-a (k - 1))) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have h_le : g (-a k) ≤ g (-a (k - 1)) := by
        have h1 := hp_neg k hk.2
        have h2 := hp_neg (k - 1) (by omega)
        have h_step := hc_inc (K - k) (by omega)
        change g (p (K - k)) ≤ g (p (K - k + 1)) at h_step
        rw [show K - k + 1 = K - (k - 1) by omega, h1, h2] at h_step
        exact h_step
      exact max_eq_right (sub_nonpos.mpr h_le)
    let e : ℕ → ℝ := fun k => g (a k)
    have he_inc : ∀ k < m - K, e k ≤ e (k + 1) := by
      intro k hk
      have h_step := hc_inc (K + k) (by omega)
      change g (p (K + k)) ≤ g (p (K + k + 1)) at h_step
      rw [show K + k + 1 = K + (k + 1) by omega, hp_pos k (by omega),
        hp_pos (k + 1) (by omega)] at h_step
      exact h_step
    have he_dec : ∀ k, m - K ≤ k → k < K → e (k + 1) ≤ e k := by
      intro k hmk hkK
      have h_step := hc_dec (K + k) (by omega) (by omega)
      change g (p (K + k + 1)) ≤ g (p (K + k)) at h_step
      rw [show K + k + 1 = K + (k + 1) by omega, hp_pos (k + 1) (by omega),
        hp_pos k (by omega)] at h_step
      exact h_step
    have hm_sub : m - K ≤ K := by omega
    have he_tel := unimodal_telescope (N := K) (b := e) ⟨m - K, hm_sub, he_inc, he_dec⟩
    have he_sup : (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one e = c m := by
      rw [unimodal_sup'_eq (N := K) (b := e) (m := m - K) hm_sub he_inc he_dec]
      dsimp only [e, c]
      rw [← hp_pos (m - K) hm_sub, show K + (m - K) = m by omega]
    have he0 : e 0 = g 0 := by
      dsimp only [e]
      rw [ha0]
    rw [he_sup, he0] at he_tel
    dsimp only [e] at he_tel
    rw [h_sum_neg, add_zero]
    exact he_tel

end KomlosConjecture.Analysis.Unimodal

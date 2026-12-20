import Main.Analysis.LogConcave
import Main.Grid.CertificateGrid
import Main.Grid.ProfileTable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KomlosConjecture.Profile.Kernel

open KomlosConjecture.Analysis.LogConcave
open KomlosConjecture.Grid.CertificateGrid
open KomlosConjecture.Grid.ProfileTable

noncomputable def segStart (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) : ℝ :=
  ∑ m : Fin M_grid, if (j : ℕ) ≤ (m : ℕ) then P.ellVal i m else 0

noncomputable def kernelBranch (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) (σ : Bool)
    (s : ℝ) : ℝ :=
  let sgn : ℝ := if σ then 1 else -1
  (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (sgn * s - segStart P i j.succ))

noncomputable def kernelFun (P : ProfileData) (i : Fin N_grid) (s : ℝ) : ℝ :=
  sInf (Set.range fun p : Fin M_grid × Bool => kernelBranch P i p.1 p.2 s)

private lemma sum_ite_le_castSucc (f : Fin M_grid → ℝ) (j : Fin M_grid) :
    (∑ m : Fin M_grid, if (j.castSucc : ℕ) ≤ (m : ℕ) then f m else 0) =
      (∑ m : Fin M_grid, if (j.succ : ℕ) ≤ (m : ℕ) then f m else 0) + f j := by
  have hsingle : f j = ∑ m : Fin M_grid, if m = j then f j else 0 :=
    (Fintype.sum_ite_eq' j (fun _ => f j)).symm
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Fin.val_castSucc, Fin.val_succ]
  rcases lt_trichotomy (m : ℕ) (j : ℕ) with hlt | heq | hgt
  · have h1 : ¬ ((j : ℕ) ≤ (m : ℕ)) := Nat.not_le_of_gt hlt
    have h2 : ¬ ((j : ℕ) + 1 ≤ (m : ℕ)) := by omega
    have h3 : m ≠ j := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, add_zero]
  · have hm : m = j := Fin.ext heq
    have h1 : (j : ℕ) ≤ (m : ℕ) := le_of_eq heq.symm
    have h2 : ¬ ((j : ℕ) + 1 ≤ (m : ℕ)) := by omega
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hm, zero_add, hm]
  · have h1 : (j : ℕ) ≤ (m : ℕ) := le_of_lt hgt
    have h2 : (j : ℕ) + 1 ≤ (m : ℕ) := Nat.succ_le_of_lt hgt
    have h3 : m ≠ j := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_gt hgt)
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, add_zero]

lemma segStart_last (P : ProfileData) (i : Fin N_grid) :
    segStart P i ⟨M_grid, by decide⟩ = 0 := by
  unfold segStart
  refine Finset.sum_eq_zero ?_
  intro m _
  exact ite_eq_right (Nat.not_le_of_gt m.isLt)

lemma segStart_zero (P : ProfileData) (i : Fin N_grid) :
    segStart P i 0 = P.LVal i := by
  unfold segStart
  change (∑ m : Fin M_grid, if ((0 : Fin (M_grid + 1)) : ℕ) ≤ (m : ℕ) then P.ellVal i m else 0) =
    ∑ m : Fin M_grid, P.ellVal i m
  refine Finset.sum_congr rfl ?_
  intro m _
  have h0 : ((0 : Fin (M_grid + 1)) : ℕ) = 0 := Fin.val_zero _
  rw [h0]
  exact ite_eq_left (Nat.zero_le _)

lemma segStart_castSucc (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    segStart P i j.castSucc = segStart P i j.succ + P.ellVal i j :=
  sum_ite_le_castSucc (fun m => P.ellVal i m) j

lemma segStart_nonneg (P : ProfileData) (i : Fin N_grid) (j : Fin (M_grid + 1)) :
    0 ≤ segStart P i j := by
  unfold segStart
  refine Finset.sum_nonneg ?_
  intro m _
  by_cases h : (j : ℕ) ≤ (m : ℕ)
  · rw [ite_eq_left h]
    exact ellVal_nonneg P i m
  · rw [ite_eq_right h]

lemma segStart_antitone (P : ProfileData) (i : Fin N_grid) :
    Antitone (segStart P i) := by
  intro j₁ j₂ hj
  have hnat : (j₁ : ℕ) ≤ (j₂ : ℕ) := Fin.le_def.mp hj
  unfold segStart
  refine Finset.sum_le_sum ?_
  intro m _
  by_cases h₂ : (j₂ : ℕ) ≤ (m : ℕ)
  · have h₁ : (j₁ : ℕ) ≤ (m : ℕ) := le_trans hnat h₂
    rw [ite_eq_left h₂, ite_eq_left h₁]
  · rw [ite_eq_right h₂]
    by_cases h₁ : (j₁ : ℕ) ≤ (m : ℕ)
    · rw [ite_eq_left h₁]
      exact ellVal_nonneg P i m
    · rw [ite_eq_right h₁]

private lemma kernelBranch_pos (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (σ : Bool) (s : ℝ) :
    0 < kernelBranch P i j σ s := by
  unfold kernelBranch
  dsimp only
  have h1 : 0 < 1 - P.hExt i j.succ := sub_pos.mpr (hExt_lt_one P i j.succ)
  exact mul_pos h1 (Real.exp_pos _)

private lemma kernelBranch_bddBelow (P : ProfileData) (i : Fin N_grid) (s : ℝ) :
    BddBelow (Set.range fun p : Fin M_grid × Bool => kernelBranch P i p.1 p.2 s) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact le_of_lt (kernelBranch_pos P i p.1 p.2 s)

private lemma finset_exists_min {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp at hs
  | @insert a s _ ih =>
    by_cases hs' : s.Nonempty
    · obtain ⟨b, hb, hmin⟩ := ih hs'
      rcases le_total (f a) (f b) with hab | hba
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact le_rfl
        · exact le_trans hab (hmin c hcs)
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hcs
        · exact hba
        · exact hmin c hcs
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hcs
      · exact le_rfl
      · exact absurd ⟨c, hcs⟩ hs'

private lemma univ_exists_min {ι : Type*} [Fintype ι] (hne : Nonempty ι) (f : ι → ℝ) :
    ∃ a : ι, ∀ b : ι, f a ≤ f b := by
  obtain ⟨p₀⟩ := hne
  obtain ⟨a, _, ha⟩ := finset_exists_min (Finset.univ : Finset ι) ⟨p₀, Finset.mem_univ p₀⟩ f
  exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩

lemma kernelFun_pos (P : ProfileData) (i : Fin N_grid) (s : ℝ) :
    0 < kernelFun P i s := by
  obtain ⟨p₀, hp₀⟩ :=
    univ_exists_min ⟨(⟨0, by decide⟩, true)⟩ (fun p : Fin M_grid × Bool => kernelBranch P i p.1 p.2 s)
  have hle : kernelBranch P i p₀.1 p₀.2 s ≤ kernelFun P i s := by
    refine le_csInf ⟨_, ⟨p₀, rfl⟩⟩ ?_
    rintro _ ⟨p, rfl⟩
    exact hp₀ p
  exact lt_of_lt_of_le (kernelBranch_pos P i p₀.1 p₀.2 s) hle

private lemma kernelBranch_neg_s (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (σ : Bool) (s : ℝ) :
    kernelBranch P i j σ (-s) = kernelBranch P i j (!σ) s := by
  unfold kernelBranch
  cases σ
  · rw [ite_eq_right Bool.false_ne_true, Bool.not_false, ite_eq_left rfl]
    apply congrArg (fun x => (1 - P.hExt i j.succ) * Real.exp x)
    ring
  · rw [ite_eq_left rfl, Bool.not_true, ite_eq_right Bool.false_ne_true]
    apply congrArg (fun x => (1 - P.hExt i j.succ) * Real.exp x)
    ring

lemma kernelFun_even (P : ProfileData) (i : Fin N_grid) (s : ℝ) :
    kernelFun P i (-s) = kernelFun P i s := by
  unfold kernelFun
  congr 1
  ext y
  constructor
  · rintro ⟨⟨j, σ⟩, rfl⟩
    exact ⟨(j, !σ), (kernelBranch_neg_s P i j σ s).symm⟩
  · rintro ⟨⟨j, σ⟩, rfl⟩
    refine ⟨(j, !σ), ?_⟩
    dsimp only
    rw [kernelBranch_neg_s]
    cases σ <;> rfl

private lemma kernelBranch_continuous (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (σ : Bool) :
    Continuous (kernelBranch P i j σ) := by
  unfold kernelBranch
  dsimp only
  have hlin : Continuous (fun s : ℝ =>
      -rGrid j * ((if σ then (1 : ℝ) else -1) * s - segStart P i j.succ)) :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  exact continuous_const.mul (Real.continuous_exp.comp hlin)

private lemma continuous_finset_csInf {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ p ∈ t, Continuous (f p)) :
    Continuous (fun x => sInf ((fun p => f p x) '' (t : Set ι))) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp at ht
  | @insert a t _ ih =>
    by_cases ht' : t.Nonempty
    · have hf' : Continuous (fun x => sInf ((fun p => f p x) '' (t : Set ι))) :=
        ih ht' (fun p hp => hf p (Finset.mem_insert_of_mem hp))
      have heq :
          (fun x => sInf ((fun p => f p x) '' ((insert a t : Finset ι) : Set ι))) =
            fun x => min (f a x) (sInf ((fun p => f p x) '' (t : Set ι))) := by
        ext x
        rw [Finset.coe_insert, Set.image_insert_eq]
        have hne : ((fun p => f p x) '' (t : Set ι)).Nonempty := by
          obtain ⟨b, hb⟩ := ht'
          exact ⟨f b x, b, Finset.mem_coe.mpr hb, rfl⟩
        have hbdd : BddBelow ((fun p => f p x) '' (t : Set ι)) := by
          obtain ⟨b, _, hmin⟩ := finset_exists_min t ht' (fun p => f p x)
          refine ⟨f b x, ?_⟩
          rintro _ ⟨p, hp, rfl⟩
          exact hmin p (Finset.mem_coe.mp hp)
        rw [csInf_insert hbdd hne]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min hf'
    · have heq :
          (fun x => sInf ((fun p => f p x) '' ((insert a t : Finset ι) : Set ι))) = f a := by
        ext x
        have himg : ((fun p => f p x) '' ((insert a t : Finset ι) : Set ι)) = {f a x} := by
          ext y
          constructor
          · rintro ⟨p, hp, rfl⟩
            rw [Finset.mem_coe] at hp
            rcases Finset.mem_insert.mp hp with rfl | hpt
            · exact Set.mem_singleton _
            · exact absurd ⟨p, hpt⟩ ht'
          · intro hy
            rw [Set.mem_singleton_iff] at hy
            exact ⟨a, Finset.mem_coe.mpr (Finset.mem_insert_self a t), hy.symm⟩
        rw [himg, csInf_singleton]
      rw [heq]
      exact hf a (Finset.mem_insert_self a t)

private lemma continuous_univ_csInf {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    {f : ι → ℝ → ℝ} (hf : ∀ p, Continuous (f p)) :
    Continuous (fun x => sInf (Set.range fun p : ι => f p x)) := by
  obtain ⟨p₀⟩ := hne
  have heq :
      (fun x => sInf (Set.range fun p : ι => f p x)) =
        fun x => sInf ((fun p => f p x) '' ((Finset.univ : Finset ι) : Set ι)) := by
    ext x
    rw [Finset.coe_univ, Set.image_univ]
  rw [heq]
  exact continuous_finset_csInf Finset.univ ⟨p₀, Finset.mem_univ p₀⟩ fun p _ => hf p

lemma kernelFun_continuous (P : ProfileData) (i : Fin N_grid) :
    Continuous (kernelFun P i) := by
  have heq : kernelFun P i =
      fun s => sInf (Set.range fun p : Fin M_grid × Bool => kernelBranch P i p.1 p.2 s) := rfl
  rw [heq]
  exact continuous_univ_csInf ⟨(⟨0, by decide⟩, true)⟩ fun p =>
    kernelBranch_continuous P i p.1 p.2

private lemma kernelBranch_logConcave (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid)
    (σ : Bool) :
    LogConcave (kernelBranch P i j σ) := by
  have h1 : 0 ≤ 1 - P.hExt i j.succ := sub_nonneg.mpr (le_of_lt (hExt_lt_one P i j.succ))
  have hexp : LogConcave (fun s : ℝ =>
      Real.exp ((-rGrid j * (if σ then (1 : ℝ) else -1)) * s + rGrid j * segStart P i j.succ)) :=
    logConcave_exp_affine (-rGrid j * (if σ then (1 : ℝ) else -1)) (rGrid j * segStart P i j.succ)
  have hmul : LogConcave (fun s : ℝ =>
      (1 - P.hExt i j.succ) *
        Real.exp ((-rGrid j * (if σ then (1 : ℝ) else -1)) * s + rGrid j * segStart P i j.succ)) :=
    logConcave_smul h1 hexp
  have heq : kernelBranch P i j σ = fun s : ℝ =>
      (1 - P.hExt i j.succ) *
        Real.exp ((-rGrid j * (if σ then (1 : ℝ) else -1)) * s + rGrid j * segStart P i j.succ) := by
    ext s
    unfold kernelBranch
    dsimp only
    apply congrArg (fun x => (1 - P.hExt i j.succ) * Real.exp x)
    ring
  rw [heq]
  exact hmul

lemma kernelFun_logConcave (P : ProfileData) (i : Fin N_grid) :
    LogConcave (kernelFun P i) := by
  let : Nonempty (Fin M_grid × Bool) := ⟨(⟨0, by decide⟩, true)⟩
  have heq : kernelFun P i =
      fun s => ⨅ p : Fin M_grid × Bool, kernelBranch P i p.1 p.2 s := by
    ext s
    rfl
  rw [heq]
  exact logConcave_iInf fun p => kernelBranch_logConcave P i p.1 p.2

private lemma rGrid_mul_ellVal (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) :
    rGrid j * P.ellVal i j =
      Real.log (1 - P.hExt i j.succ) - Real.log (1 - P.hExt i j.castSucc) := by
  have hx : xGrid j.succ ≠ 0 := (xGrid_succ_pos j).ne'
  have h1 : 0 < 1 - P.hExt i j.succ := sub_pos.mpr (hExt_lt_one P i j.succ)
  have h2 : 0 < 1 - P.hExt i j.castSucc := sub_pos.mpr (hExt_lt_one P i j.castSucc)
  have hprod : rGrid j * P.ellVal i j =
      Real.log ((1 - P.hExt i j.succ) / (1 - P.hExt i j.castSucc)) := by
    rw [ellVal_eq, rGrid_eq j]
    field_simp [hx]
  rw [hprod, Real.log_div h1.ne' h2.ne']

private lemma log_one_sub_hExt_add_sum (P : ProfileData) (i : Fin N_grid)
    (p : Fin (M_grid + 1)) :
    Real.log (1 - P.hExt i p) +
        (∑ m : Fin M_grid, if (p : ℕ) ≤ (m : ℕ) then rGrid m * P.ellVal i m else 0) = 0 := by
  have hstep : ∀ d : ℕ, ∀ q : Fin (M_grid + 1), M_grid - (q : ℕ) = d →
      Real.log (1 - P.hExt i q) +
        (∑ m : Fin M_grid, if (q : ℕ) ≤ (m : ℕ) then rGrid m * P.ellVal i m else 0) = 0 := by
    intro d
    induction d with
    | zero =>
      intro q hq
      have hq_eq : (q : ℕ) = M_grid := by
        have := q.isLt
        omega
      have hq_fin : q = ⟨M_grid, by decide⟩ := Fin.ext hq_eq
      rw [hq_fin, hExt_last P i, sub_zero, Real.log_one, zero_add]
      refine Finset.sum_eq_zero ?_
      intro m _
      exact ite_eq_right (Nat.not_le_of_gt m.isLt)
    | succ d ih =>
      intro q hq
      have hq_lt : (q : ℕ) < M_grid := by omega
      let j : Fin M_grid := ⟨q.1, hq_lt⟩
      have hj_cast : j.castSucc = q := by
        rw [Fin.ext_iff, Fin.val_castSucc]
      have hj_diff : M_grid - (j.succ : ℕ) = d := by
        rw [Fin.val_succ]
        have hq_val : (j : ℕ) = (q : ℕ) := rfl
        rw [hq_val]
        omega
      have h_ih := ih j.succ hj_diff
      rw [← hj_cast, sum_ite_le_castSucc (fun m => rGrid m * P.ellVal i m) j]
      have hlog : Real.log (1 - P.hExt i j.castSucc) + rGrid j * P.ellVal i j =
          Real.log (1 - P.hExt i j.succ) := by
        rw [rGrid_mul_ellVal P i j]
        ring
      linarith
  exact hstep (M_grid - (p : ℕ)) p rfl

private lemma log_kernelBranch_true (P : ProfileData) (i : Fin N_grid) (m : Fin M_grid) (s : ℝ) :
    Real.log (kernelBranch P i m true s) =
      -rGrid m * s + ∑ x : Fin M_grid,
        if (m : ℕ) < (x : ℕ) then (rGrid m - rGrid x) * P.ellVal i x else 0 := by
  unfold kernelBranch
  dsimp only
  have h1 : 1 - P.hExt i m.succ ≠ 0 := (sub_pos.mpr (hExt_lt_one P i m.succ)).ne'
  have h2 : Real.exp (-rGrid m * ((if true then (1 : ℝ) else -1) * s - segStart P i m.succ)) ≠ 0 :=
    (Real.exp_pos _).ne'
  have hite : (if (true : Bool) then (1 : ℝ) else -1) = 1 := ite_eq_left rfl
  rw [Real.log_mul h1 h2, Real.log_exp, hite, one_mul]
  have hlog : Real.log (1 - P.hExt i m.succ) =
      - ∑ x : Fin M_grid, if (m.succ : ℕ) ≤ (x : ℕ) then rGrid x * P.ellVal i x else 0 := by
    linarith [log_one_sub_hExt_add_sum P i m.succ]
  rw [hlog]
  unfold segStart
  have hmul_sum : rGrid m * ∑ x : Fin M_grid, (if (m.succ : ℕ) ≤ (x : ℕ) then P.ellVal i x else 0) =
      ∑ x : Fin M_grid, (if (m.succ : ℕ) ≤ (x : ℕ) then rGrid m * P.ellVal i x else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro x _
    by_cases h : (m.succ : ℕ) ≤ (x : ℕ)
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hdiff_sum :
      (∑ x : Fin M_grid, (if (m.succ : ℕ) ≤ (x : ℕ) then rGrid m * P.ellVal i x else 0)) -
        (∑ x : Fin M_grid, (if (m.succ : ℕ) ≤ (x : ℕ) then rGrid x * P.ellVal i x else 0)) =
      ∑ x : Fin M_grid, (if (m : ℕ) < (x : ℕ) then (rGrid m - rGrid x) * P.ellVal i x else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    have hiff : (m.succ : ℕ) ≤ (x : ℕ) ↔ (m : ℕ) < (x : ℕ) := by
      rw [Fin.val_succ]
      exact Nat.succ_le_iff
    by_cases h : (m : ℕ) < (x : ℕ)
    · have h' : (m.succ : ℕ) ≤ (x : ℕ) := hiff.mpr h
      rw [ite_eq_left h', ite_eq_left h', ite_eq_left h]
      ring
    · have h' : ¬ ((m.succ : ℕ) ≤ (x : ℕ)) := fun hle => h (hiff.mp hle)
      rw [ite_eq_right h', ite_eq_right h', ite_eq_right h, sub_zero]
  calc
    (- ∑ x : Fin M_grid, if (m.succ : ℕ) ≤ (x : ℕ) then rGrid x * P.ellVal i x else 0) +
        (-rGrid m * (s - ∑ x : Fin M_grid, if (m.succ : ℕ) ≤ (x : ℕ) then P.ellVal i x else 0))
      = -rGrid m * s +
          ((rGrid m * ∑ x : Fin M_grid, if (m.succ : ℕ) ≤ (x : ℕ) then P.ellVal i x else 0) -
            ∑ x : Fin M_grid, if (m.succ : ℕ) ≤ (x : ℕ) then rGrid x * P.ellVal i x else 0) := by
          ring
    _ = -rGrid m * s +
          ∑ x : Fin M_grid, if (m : ℕ) < (x : ℕ) then (rGrid m - rGrid x) * P.ellVal i x else 0 := by
          rw [hmul_sum, hdiff_sum]

private lemma kernelBranch_true_le_of_segment (P : ProfileData) (i : Fin N_grid) (j k : Fin M_grid)
    {s : ℝ} (hs : s ∈ Set.Icc (segStart P i j.succ) (segStart P i j.castSucc)) :
    kernelBranch P i j true s ≤ kernelBranch P i k true s := by
  rw [← Real.log_le_log_iff (kernelBranch_pos P i j true s) (kernelBranch_pos P i k true s)]
  rw [log_kernelBranch_true P i j s, log_kernelBranch_true P i k s, ← sub_nonneg]
  rcases le_or_gt (j : ℕ) (k : ℕ) with hjk | hkj
  · have hrjk : 0 ≤ rGrid j - rGrid k := by
      have hanti : rGrid k ≤ rGrid j := rGrid_strictAnti.antitone (Fin.le_def.mpr hjk)
      linarith
    have hdiff_s : (rGrid j - rGrid k) * segStart P i j.succ ≤ (-rGrid k * s) - (-rGrid j * s) := by
      calc
        (rGrid j - rGrid k) * segStart P i j.succ
          ≤ (rGrid j - rGrid k) * s := mul_le_mul_of_nonneg_left hs.1 hrjk
        _ = (-rGrid k * s) - (-rGrid j * s) := by ring
    have hsum_nonneg : 0 ≤ ∑ x : Fin M_grid,
        ((if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0) +
          (if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
          (if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)) := by
      refine Finset.sum_nonneg ?_
      intro x _
      by_cases hkx : (k : ℕ) < (x : ℕ)
      · have hjx : (j : ℕ) < (x : ℕ) := lt_of_le_of_lt hjk hkx
        rw [ite_eq_left hjx, ite_eq_left hkx, ite_eq_left hjx]
        have heq : (rGrid j - rGrid k) * P.ellVal i x + (rGrid k - rGrid x) * P.ellVal i x -
            (rGrid j - rGrid x) * P.ellVal i x = 0 := by ring
        rw [heq]
      · rw [ite_eq_right hkx]
        by_cases hjx : (j : ℕ) < (x : ℕ)
        · rw [ite_eq_left hjx, ite_eq_left hjx]
          have hxk : (x : ℕ) ≤ (k : ℕ) := not_lt.mp hkx
          have hrkx : 0 ≤ rGrid x - rGrid k := by
            have := rGrid_strictAnti.antitone (Fin.le_def.mpr hxk)
            linarith
          have hprod : 0 ≤ (rGrid x - rGrid k) * P.ellVal i x :=
            mul_nonneg hrkx (ellVal_nonneg P i x)
          have heq : (rGrid j - rGrid k) * P.ellVal i x + 0 -
              (rGrid j - rGrid x) * P.ellVal i x = (rGrid x - rGrid k) * P.ellVal i x := by ring
          rw [heq]
          exact hprod
        · rw [ite_eq_right hjx, ite_eq_right hjx]
          linarith
    have hseg : (rGrid j - rGrid k) * segStart P i j.succ =
        ∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0 := by
      unfold segStart
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      have hiff : (j.succ : ℕ) ≤ (x : ℕ) ↔ (j : ℕ) < (x : ℕ) := by
        rw [Fin.val_succ]
        exact Nat.succ_le_iff
      by_cases h : (j : ℕ) < (x : ℕ)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hle => h (hiff.mp hle)), ite_eq_right h, mul_zero]
    have hcomb :
        (rGrid j - rGrid k) * segStart P i j.succ +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) ≤
          (-rGrid k * s + ∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (-rGrid j * s + ∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
      calc
        (rGrid j - rGrid k) * segStart P i j.succ +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)
          ≤ ((-rGrid k * s) - (-rGrid j * s)) +
              (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
            linarith
        _ = (-rGrid k * s + ∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (-rGrid j * s + ∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
            ring
    have heq_sum :
        (rGrid j - rGrid k) * segStart P i j.succ +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) =
          ∑ x : Fin M_grid,
            ((if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0) +
              (if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)) := by
      rw [hseg, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [heq_sum] at hcomb
    exact le_trans hsum_nonneg hcomb
  · have hrkj : 0 ≤ rGrid k - rGrid j := by
      have hanti : rGrid j ≤ rGrid k := rGrid_strictAnti.antitone (Fin.le_def.mpr (le_of_lt hkj))
      linarith
    have hdiff_s : (rGrid j - rGrid k) * segStart P i j.castSucc ≤ (-rGrid k * s) - (-rGrid j * s) := by
      have hle : (rGrid k - rGrid j) * s ≤ (rGrid k - rGrid j) * segStart P i j.castSucc :=
        mul_le_mul_of_nonneg_left hs.2 hrkj
      have h1 : (rGrid k - rGrid j) * s = -((-rGrid k * s) - (-rGrid j * s)) := by ring
      have h2 : (rGrid k - rGrid j) * segStart P i j.castSucc =
          -((rGrid j - rGrid k) * segStart P i j.castSucc) := by ring
      linarith
    have hsum_nonneg : 0 ≤ ∑ x : Fin M_grid,
        ((if (j : ℕ) ≤ (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0) +
          (if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
          (if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)) := by
      refine Finset.sum_nonneg ?_
      intro x _
      by_cases hjx : (j : ℕ) < (x : ℕ)
      · have hjx_le : (j : ℕ) ≤ (x : ℕ) := le_of_lt hjx
        have hkx : (k : ℕ) < (x : ℕ) := lt_trans hkj hjx
        rw [ite_eq_left hjx_le, ite_eq_left hkx, ite_eq_left hjx]
        have heq : (rGrid j - rGrid k) * P.ellVal i x + (rGrid k - rGrid x) * P.ellVal i x -
            (rGrid j - rGrid x) * P.ellVal i x = 0 := by ring
        rw [heq]
      · rw [ite_eq_right hjx]
        by_cases hjx_le : (j : ℕ) ≤ (x : ℕ)
        · have hx_eq : x = j := Fin.ext (le_antisymm (not_lt.mp hjx) hjx_le)
          have hkx : (k : ℕ) < (x : ℕ) := lt_of_lt_of_le hkj hjx_le
          rw [ite_eq_left hjx_le, ite_eq_left hkx, hx_eq]
          have heq : (rGrid j - rGrid k) * P.ellVal i j +
              (rGrid k - rGrid j) * P.ellVal i j - 0 = 0 := by ring
          rw [heq]
        · rw [ite_eq_right hjx_le]
          by_cases hkx : (k : ℕ) < (x : ℕ)
          · rw [ite_eq_left hkx]
            have hrkx : 0 ≤ rGrid k - rGrid x := by
              have := rGrid_strictAnti.antitone (Fin.le_def.mpr (le_of_lt hkx))
              linarith
            have hprod : 0 ≤ (rGrid k - rGrid x) * P.ellVal i x :=
              mul_nonneg hrkx (ellVal_nonneg P i x)
            have heq : 0 + (rGrid k - rGrid x) * P.ellVal i x - 0 =
                (rGrid k - rGrid x) * P.ellVal i x := by ring
            rw [heq]
            exact hprod
          · rw [ite_eq_right hkx]
            linarith
    have hseg : (rGrid j - rGrid k) * segStart P i j.castSucc =
        ∑ x : Fin M_grid, if (j : ℕ) ≤ (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0 := by
      unfold segStart
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [Fin.val_castSucc]
      by_cases h : (j : ℕ) ≤ (x : ℕ)
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    have hcomb :
        (rGrid j - rGrid k) * segStart P i j.castSucc +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) ≤
          (-rGrid k * s + ∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (-rGrid j * s + ∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
      calc
        (rGrid j - rGrid k) * segStart P i j.castSucc +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)
          ≤ ((-rGrid k * s) - (-rGrid j * s)) +
              (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
            linarith
        _ = (-rGrid k * s + ∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (-rGrid j * s + ∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) := by
            ring
    have heq_sum :
        (rGrid j - rGrid k) * segStart P i j.castSucc +
            (∑ x : Fin M_grid, if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
            (∑ x : Fin M_grid, if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0) =
          ∑ x : Fin M_grid,
            ((if (j : ℕ) ≤ (x : ℕ) then (rGrid j - rGrid k) * P.ellVal i x else 0) +
              (if (k : ℕ) < (x : ℕ) then (rGrid k - rGrid x) * P.ellVal i x else 0) -
              (if (j : ℕ) < (x : ℕ) then (rGrid j - rGrid x) * P.ellVal i x else 0)) := by
      rw [hseg, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [heq_sum] at hcomb
    exact le_trans hsum_nonneg hcomb

private lemma kernelBranch_true_le_bool (P : ProfileData) (i : Fin N_grid) (k : Fin M_grid)
    (σ : Bool) {s : ℝ} (hs : 0 ≤ s) :
    kernelBranch P i k true s ≤ kernelBranch P i k σ s := by
  cases σ
  · unfold kernelBranch
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (sub_nonneg.mpr (le_of_lt (hExt_lt_one P i k.succ)))
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (rGrid_pos k)))
  · exact le_rfl

lemma kernelFun_on_segment (P : ProfileData) (i : Fin N_grid) (j : Fin M_grid) {s : ℝ}
    (hs : s ∈ Set.Icc (segStart P i j.succ) (segStart P i j.castSucc)) :
    kernelFun P i s = (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (s - segStart P i j.succ)) := by
  have hbranch :
      kernelBranch P i j true s =
        (1 - P.hExt i j.succ) * Real.exp (-rGrid j * (s - segStart P i j.succ)) := by
    unfold kernelBranch
    dsimp only
    rw [ite_eq_left rfl, one_mul]
  rw [← hbranch]
  refine le_antisymm ?_ ?_
  · unfold kernelFun
    exact csInf_le (kernelBranch_bddBelow P i s) ⟨(j, true), rfl⟩
  · unfold kernelFun
    refine le_csInf ⟨_, ⟨(j, true), rfl⟩⟩ ?_
    rintro _ ⟨⟨k, σ⟩, rfl⟩
    have hs_nonneg : 0 ≤ s := le_trans (segStart_nonneg P i j.succ) hs.1
    exact le_trans (kernelBranch_true_le_of_segment P i j k hs)
      (kernelBranch_true_le_bool P i k σ hs_nonneg)

lemma kernelFun_zero (P : ProfileData) (i : Fin N_grid) :
    kernelFun P i 0 = 1 := by
  let j : Fin M_grid := ⟨M_grid - 1, by decide⟩
  have hj_succ : j.succ = ⟨M_grid, by decide⟩ := by
    rw [Fin.ext_iff, Fin.val_succ]
    decide
  have hseg_succ : segStart P i j.succ = 0 := by
    rw [hj_succ]
    exact segStart_last P i
  have hs : (0 : ℝ) ∈ Set.Icc (segStart P i j.succ) (segStart P i j.castSucc) := by
    rw [hseg_succ]
    exact ⟨le_rfl, segStart_nonneg P i j.castSucc⟩
  rw [kernelFun_on_segment P i j hs, hseg_succ, hj_succ, hExt_last P i,
    sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one]

lemma kernelFun_le_one (P : ProfileData) (i : Fin N_grid) (s : ℝ) :
    kernelFun P i s ≤ 1 := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → kernelFun P i t ≤ 1 := by
    intro t ht
    let j : Fin M_grid := ⟨M_grid - 1, by decide⟩
    have hj_succ : j.succ = ⟨M_grid, by decide⟩ := by
      rw [Fin.ext_iff, Fin.val_succ]
      decide
    have hle : kernelFun P i t ≤ kernelBranch P i j true t := by
      unfold kernelFun
      exact csInf_le (kernelBranch_bddBelow P i t) ⟨(j, true), rfl⟩
    have hseg : segStart P i j.succ = 0 := by
      rw [hj_succ]
      exact segStart_last P i
    have hh : P.hExt i j.succ = 0 := by
      rw [hj_succ]
      exact hExt_last P i
    have hbranch : kernelBranch P i j true t = Real.exp (-rGrid j * t) := by
      unfold kernelBranch
      dsimp only
      rw [ite_eq_left rfl, one_mul, hh, hseg, sub_zero, sub_zero, one_mul]
    have hexp : Real.exp (-rGrid j * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hmul : 0 ≤ rGrid j * t := mul_nonneg (le_of_lt (rGrid_pos j)) ht
      linarith [neg_mul (rGrid j) t]
    exact le_trans hle (by rw [hbranch]; exact hexp)
  rcases le_total 0 s with hs | hs
  · exact hnonneg s hs
  · rw [← kernelFun_even P i s]
    exact hnonneg (-s) (neg_nonneg.mpr hs)

end KomlosConjecture.Profile.Kernel

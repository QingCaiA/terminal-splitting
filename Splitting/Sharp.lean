import Splitting.Syl
import Splitting.Major

/-!
Sharp unit-fraction gaps at the first strict crossing of a reciprocal.
The lower-side bound specializes Ambro and Barcău, Proposition 1.4.
The upper side compares with the last integer strictly below the remaining
greedy denominator, using a weighted product estimate.
-/

noncomputable section
namespace Splitting
open Finset

private theorem integral_sum (d : ℕ → ℕ) {n : ℕ} (hd : ∀ i < n, 0 < d i) :
    ∃ a : ℕ, (∑ i ∈ range n, 1 / (d i : ℝ)) * ((∏ i ∈ range n, d i : ℕ) : ℝ) = a := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (fun i hi => hd i (by omega))
    refine ⟨a * d n + ∏ i ∈ range n, d i, ?_⟩
    have hdn : 0 < (d n : ℝ) := by exact_mod_cast hd n (by omega)
    rw [sum_range_succ, prod_range_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ← ha]
    field_simp
    ring

private theorem lower_discrete {p n : ℕ} (hp : 0 < p) (d : ℕ → ℕ) (hd : ∀ i < n, 0 < d i)
    (hlt : (∑ i ∈ range n, 1 / (d i : ℝ)) < 1 / (p : ℝ)) :
    1 ≤ (1 / (p : ℝ) - (∑ i ∈ range n, 1 / (d i : ℝ))) *
      (p : ℝ) * ((∏ i ∈ range n, d i : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := integral_sum d hd
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hdp : 0 < ((∏ i ∈ range n, d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun i hi => hd i (mem_range.mp hi))
  have hl := mul_lt_mul_of_pos_right ((lt_div_iff₀ hpr).mp hlt) hdp
  rw [mul_right_comm, ha, one_mul] at hl
  have hnat : a * p + 1 ≤ ∏ i ∈ range n, d i :=
    Nat.succ_le_of_lt (by exact_mod_cast hl)
  rw [sub_mul, one_div_mul_cancel hpr.ne', sub_mul, mul_right_comm
    (∑ i ∈ range n, 1 / (d i : ℝ)), ha, one_mul, le_sub_iff_add_le']
  exact_mod_cast hnat

private theorem upper_discrete {p n : ℕ} (hp : 0 < p) (d : ℕ → ℕ) (hd : ∀ i < n, 0 < d i)
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range n, 1 / (d i : ℝ)) :
    1 ≤ ((∑ i ∈ range n, 1 / (d i : ℝ)) - 1 / (p : ℝ)) *
      (p : ℝ) * ((∏ i ∈ range n, d i : ℕ) : ℝ) := by
  obtain ⟨a, ha⟩ := integral_sum d hd
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hdp : 0 < ((∏ i ∈ range n, d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun i hi => hd i (mem_range.mp hi))
  have hl := mul_lt_mul_of_pos_right ((div_lt_iff₀ hpr).mp hgt) hdp
  rw [mul_right_comm (∑ i ∈ range n, 1 / (d i : ℝ)), ha, one_mul] at hl
  have hnat : (∏ i ∈ range n, d i) + 1 ≤ a * p :=
    Nat.succ_le_of_lt (by exact_mod_cast hl)
  rw [sub_mul, one_div_mul_cancel hpr.ne', sub_mul, mul_right_comm
    (∑ i ∈ range n, 1 / (d i : ℝ)), ha, one_mul, le_sub_iff_add_le']
  exact_mod_cast hnat

private theorem discrepancy_ratio {d e : ℕ → ℕ} {n : ℕ} {p w t : ℝ}
    (hd : ∀ i ≤ n, 0 < d i) (hw : p * ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) = w)
    (ht : 1 ≤ t * p * ((∏ i ∈ range (n+1), d i : ℕ) : ℝ)) :
    ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) / ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) ≤ w * t := by
  have hdp : 0 < ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun i hi => hd i (Nat.le_of_lt_succ (mem_range.mp hi)))
  apply (div_le_iff₀ hdp).mpr
  have hmul := mul_le_mul_of_nonneg_left ht
    (Nat.cast_nonneg (α := ℝ) (∏ i ∈ range (n+1), e i))
  rw [← hw]
  linarith only [hmul]

/-- The reciprocal case of Ambro and Barcău, Proposition 1.4. -/
theorem strict_prefix_bound {p n : ℕ} (hp : 0 < p) (d : ℕ → ℕ)
    (hd : ∀ i < n, 0 < d i) (hm : ∀ i, i+1 < n → d i ≤ d (i+1))
    (hlt : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ)) :
    (∑ i ∈ range n, 1 / (d i : ℝ)) ≤ 1 / (p : ℝ) - 1 / (syl p n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [syl]
    | succ n =>
      let e (i : ℕ) := syl p i + 1
      have hd' (i) (hi : i ≤ n) := hd i (by omega)
      have hpre (m) (hm' : m ≤ n) : (∑ i ∈ range m, 1 / (d i : ℝ)) ≤
          ∑ i ∈ range m, 1 / (e i : ℝ) := by
        unfold e
        rw [greedy_sum hp]
        exact ih m (by omega) (fun i hi => hd i (by omega)) (fun i hi => hm i (by omega))
          (fun i hi => hlt i (by omega))
      have hcomp := compare_products d e hd' (fun _ _ => Nat.succ_pos _)
        (fun i hi => hm i (by omega)) hpre
      have hprod : (p : ℝ) * ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) =
          (syl p (n+1) : ℝ) := by exact_mod_cast greedy_prod p (n+1)
      have h := hcomp.trans (discrepancy_ratio hd' hprod (lower_discrete hp d hd (hlt _ le_rfl)))
      unfold e at h
      rw [greedy_sum hp] at h
      have hs : 0 < (syl p (n+1) : ℝ) := by exact_mod_cast hp.trans_le (le_syl p _)
      by_contra! hbad
      have hminor := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (hd' n le_rfl))
        (sub_pos.mpr hbad)
      have hneg := (lt_div_iff₀ hs).mp (show
        1 / (p : ℝ) - (∑ i ∈ range (n+1), 1 / (d i : ℝ)) < 1 / (syl p (n+1) : ℝ)
        by linarith only [hbad])
      linarith only [h, hminor, hneg]

/-- A strict crossing with the smallest allowed excess must have this ordered shape. -/
noncomputable def upperShape (p n i : ℕ) : ℕ := if i < n then syl p i + 1 else syl p n - 1

theorem upperShape_sum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ i ∈ range (n+1), 1 / (upperShape p n i : ℝ)) =
    1 / (p : ℝ) + 1 / ((syl p n : ℝ) * ((syl p n : ℝ) - 1)) := by
  have hs : 1 < (syl p n : ℝ) := by exact_mod_cast (show 1 < syl p n from hp.trans (le_syl p n))
  have hs' : (1 : ℕ) ≤ syl p n := (show 1 ≤ p by omega).trans (le_syl p n)
  have hgreedy : (∑ i ∈ range n, 1 / (upperShape p n i : ℝ)) =
      ∑ i ∈ range n, 1 / ((syl p i + 1 : ℕ) : ℝ) :=
    sum_congr rfl fun i hi => by rw [upperShape, if_pos (mem_range.mp hi)]
  rw [sum_range_succ, hgreedy, greedy_sum (by omega), upperShape, if_neg (lt_irrefl n),
    Nat.cast_sub hs', Nat.cast_one]
  have hpos := sub_pos.mpr hs
  have hspos := one_pos.trans hs
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  field_simp
  ring

private theorem upperShape_prod {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p : ℝ) * ((∏ i ∈ range (n+1), upperShape p n i : ℕ) : ℝ) =
      (syl p n : ℝ) * ((syl p n : ℝ) - 1) := by
  have hgreedy : (∏ i ∈ range n, upperShape p n i) = ∏ i ∈ range n, (syl p i + 1) :=
    prod_congr rfl fun i hi => by rw [upperShape, if_pos (mem_range.mp hi)]
  have hs : 1 ≤ syl p n := (show 1 ≤ p by omega).trans (le_syl p n)
  rw [prod_range_succ, hgreedy, upperShape, if_neg (lt_irrefl n), ← Nat.cast_mul,
    ← mul_assoc, greedy_prod, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one]

private theorem weighted_lower_bound {w a t : ℝ} (hw : 0 < w) (ha : a < w)
    (h : 1 + a * (t - 1 / w) < w * t) : 1 / w < t := by
  by_contra! hb
  have ha' := mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hb)
  have hh : w * (1 / w) = 1 := by field_simp
  linarith only [h, ha', hh]

/-- Any other shape has strictly larger excess. Denominators can repeat. -/
theorem sharp_excess_strict {p n : ℕ} (hp : 2 ≤ p) (d : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ))
    (hne : ∃ i ≤ n, d i ≠ upperShape p n i) :
    1 / ((syl p n : ℝ) * ((syl p n : ℝ) - 1)) <
      (∑ i ∈ range (n+1), 1 / (d i : ℝ)) - 1 / (p : ℝ) := by
  have hp' : 0 < p := by omega
  have hs : 2 ≤ syl p n := hp.trans (le_syl p n)
  have hs' : (2 : ℝ) ≤ syl p n := by exact_mod_cast hs
  have hspos : (0 : ℝ) < syl p n := by linarith only [hs']
  have he (i : ℕ) (_ : i ≤ n) : 0 < upperShape p n i := by
    unfold upperShape
    split <;> omega
  have hbelow (m) (hm' : m ≤ n) : (∑ i ∈ range m, 1 / (d i : ℝ)) ≤
      1 / (p : ℝ) - 1 / (syl p m : ℝ) :=
    strict_prefix_bound hp' d (fun i hi => hd i (by omega)) (fun i hi => hm i (by omega))
      (fun i hi => hpre i (by omega))
  have hprefix (m) (hm' : m ≤ n) : (∑ i ∈ range m, 1 / (d i : ℝ)) ≤
      ∑ i ∈ range m, 1 / (upperShape p n i : ℝ) := by
    refine (hbelow m hm').trans_eq ?_
    rw [← greedy_sum hp']
    exact sum_congr rfl fun i hi => by
      rw [upperShape, if_pos ((mem_range.mp hi).trans_le hm')]
  have hlast : (d n : ℝ) < syl p n := by
    have hpos : (0 : ℝ) < d n := by exact_mod_cast hd n le_rfl
    have hrev : 1 / (syl p n : ℝ) < 1 / (d n : ℝ) := by
      rw [sum_range_succ] at hgt
      linarith only [hgt, hbelow n le_rfl]
    exact (one_div_lt_one_div hspos hpos).mp hrev
  have hcomp := compare_products_strict d (upperShape p n) hd he hm hprefix hne
  have h := hcomp.trans_le (discrepancy_ratio hd (upperShape_prod hp n)
    (upper_discrete hp' d (fun i hi => hd i (by omega)) hgt))
  rw [upperShape_sum hp, ← sub_sub] at h
  exact weighted_lower_bound (mul_pos hspos (by linarith only [hs']))
    (hlast.trans_le (le_mul_of_one_le_right hspos.le (by linarith only [hs']))) h

/-- The optimal strict excess at the first crossing, with arbitrary positive
integer denominators in nondecreasing order. -/
theorem sharp_excess {p n : ℕ} (hp : 2 ≤ p) (d : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ)) :
    1 / ((syl p n : ℝ) * ((syl p n : ℝ) - 1)) ≤
      (∑ i ∈ range (n+1), 1 / (d i : ℝ)) - 1 / (p : ℝ) := by
  by_cases hne : ∃ i ≤ n, d i ≠ upperShape p n i
  · exact (sharp_excess_strict hp d hd hm hpre hgt hne).le
  push_neg at hne
  have heq : (∑ i ∈ range (n+1), 1 / (d i : ℝ)) =
      ∑ i ∈ range (n+1), 1 / (upperShape p n i : ℝ) :=
    sum_congr rfl fun i hi => by rw [hne i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [heq, upperShape_sum hp]
  linarith

end Splitting

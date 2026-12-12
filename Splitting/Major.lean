import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A quantitative prefix comparison for reciprocals.  The proof uses the
tangent inequality for the logarithm and summation by parts.
-/

noncomputable section
namespace Splitting

open Finset

private lemma weighted_prefix {n : ℕ} (w a : ℕ → ℝ)
    (hm : ∀ i < n, w i ≤ w (i+1))
    (ha : ∀ m ≤ n, 0 ≤ ∑ i ∈ range m, a i) :
    (∑ i ∈ range (n+1), w i * a i) ≤ w n * ∑ i ∈ range (n+1), a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ _ (n+1), sum_range_succ a (n+1), mul_add]
    refine add_le_add ?_ le_rfl
    exact (ih (fun i hi => hm i (by omega)) (fun i hi => ha i (by omega))).trans
      (mul_le_mul_of_nonneg_right (hm n (by omega)) (ha _ le_rfl))

private lemma reciprocal_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / b - 1 = a * (1 / b - 1 / a) := by
  field_simp
  ring

/-- Strict prefix-product comparison when at least one entry differs. -/
theorem compare_products_strict {n : ℕ} (d e : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (he : ∀ i ≤ n, 0 < e i)
    (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) ≤ ∑ i ∈ range m, 1 / (e i : ℝ))
    (hne : ∃ i ≤ n, d i ≠ e i) :
    1 + (d n : ℝ) * ((∑ i ∈ range (n+1), 1 / (d i : ℝ)) -
      ∑ i ∈ range (n+1), 1 / (e i : ℝ)) <
    ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) / ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) := by
  let s := range (n+1)
  have hd' (i) (hi : i ∈ s) : 0 < (d i : ℝ) :=
    Nat.cast_pos.mpr (hd i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have he' (i) (hi : i ∈ s) : 0 < (e i : ℝ) :=
    Nat.cast_pos.mpr (he i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hp : 0 < ∏ i ∈ s, (d i : ℝ) := prod_pos hd'
  have hq : 0 < ∏ i ∈ s, (e i : ℝ) := prod_pos he'
  have ht := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne', Real.log_prod _ _ (fun i hi => (he' i hi).ne'),
      Real.log_prod _ _ (fun i hi => (hd' i hi).ne')] at ht
  have hsum : (∑ i ∈ s, (Real.log (d i : ℝ) - Real.log (e i : ℝ))) <
      ∑ i ∈ s, (d i : ℝ) * (1 / (e i : ℝ) - 1 / (d i : ℝ)) := by
    apply sum_lt_sum
    · intro i hi
      rw [← reciprocal_weight (hd' i hi) (he' i hi),
        ← Real.log_div (hd' i hi).ne' (he' i hi).ne']
      exact Real.log_le_sub_one_of_pos (div_pos (hd' i hi) (he' i hi))
    · obtain ⟨i, hi, hdiff⟩ := hne
      have his : i ∈ s := mem_range.mpr (Nat.lt_succ_of_le hi)
      refine ⟨i, his, ?_⟩
      rw [← reciprocal_weight (hd' i his) (he' i his),
        ← Real.log_div (hd' i his).ne' (he' i his).ne']
      apply Real.log_lt_sub_one_of_pos (div_pos (hd' i his) (he' i his))
      exact fun heq => hdiff (Nat.cast_inj.mp ((div_eq_one_iff_eq (he' i his).ne').mp heq))
  have hw := weighted_prefix (n := n) (fun i => (d i : ℝ))
    (fun i => 1 / (e i : ℝ) - 1 / (d i : ℝ))
    (fun i hi => Nat.cast_le.mpr (hm i hi))
    (fun m hm' => by rw [sum_sub_distrib]; exact sub_nonneg.mpr (hpre m hm'))
  have hfin := hsum.trans_le hw
  rw [sum_sub_distrib, sum_sub_distrib] at hfin
  rw [Nat.cast_prod, Nat.cast_prod]
  unfold s at ht hfin
  linarith only [ht, hfin]

/-- A lower bound for the product ratio in terms of the final prefix
difference.  Only the first sequence is required to be nondecreasing. -/
theorem compare_products {n : ℕ} (d e : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (he : ∀ i ≤ n, 0 < e i)
    (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) ≤ ∑ i ∈ range m, 1 / (e i : ℝ)) :
    1 + (d n : ℝ) * ((∑ i ∈ range (n+1), 1 / (d i : ℝ)) -
      ∑ i ∈ range (n+1), 1 / (e i : ℝ)) ≤
    ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) / ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) := by
  by_cases hne : ∃ i ≤ n, d i ≠ e i
  · exact (compare_products_strict d e hd he hm hpre hne).le
  push_neg at hne
  have hh (i) (hi : i ∈ range (n+1)) := hne i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hs := sum_congr (rfl : range (n+1) = _) (f := fun i => 1 / (d i : ℝ))
    (g := fun i => 1 / (e i : ℝ)) (fun i hi => by simp only [hh i hi])
  have hp := prod_congr (rfl : range (n+1) = _) hh
  have hpos : 0 < ((∏ i ∈ range (n+1), e i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (prod_pos fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [hs, hp, sub_self, mul_zero, add_zero, div_self hpos.ne']

end Splitting

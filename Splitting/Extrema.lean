import Splitting.Sharp

/-! The same chain maximizes the product and minimizes the excess. -/
noncomputable section
namespace Splitting
open Finset

theorem shape_product (p n : ℕ) :
    p * (∏ i ∈ range (n+1), upperShape p n i) = syl p n * (syl p n-1) := by
  have hgreedy : (∏ i ∈ range n, upperShape p n i) = ∏ i ∈ range n, (syl p i + 1) :=
    prod_congr rfl fun i hi => by rw [upperShape, if_pos (mem_range.mp hi)]
  rw [prod_range_succ, hgreedy, upperShape, if_neg (lt_irrefl n), ← mul_assoc, greedy_prod]

theorem shape_admissible {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∀ i ≤ n, 0 < upperShape p n i) ∧
    (∀ i < n, upperShape p n i < upperShape p n (i+1)) ∧
    (∀ m ≤ n, (∑ i ∈ range m, 1 / (upperShape p n i : ℝ)) < 1 / (p : ℝ)) ∧
    1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (upperShape p n i : ℝ) := by
  have hp' : 0 < p := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i _
    have := le_syl p n
    unfold upperShape
    split <;> omega
  · intro i hi
    have hs := le_syl p i
    have h : syl p i + 1 < syl p (i+1) - 1 := by
      rw [syl_step]
      have h' : syl p i + 2 < syl p i * (syl p i + 1) := by nlinarith
      omega
    rw [upperShape, if_pos hi, upperShape]
    split
    · omega
    · rwa [← show i+1 = n by omega]
  · intro m hm
    have he : (∑ i ∈ range m, 1 / (upperShape p n i : ℝ)) =
        ∑ i ∈ range m, 1 / ((syl p i + 1 : ℕ) : ℝ) :=
      sum_congr rfl fun i hi => by rw [upperShape, if_pos ((mem_range.mp hi).trans_le hm)]
    rw [he, greedy_sum hp']
    exact sub_lt_self _ (one_div_pos.mpr (Nat.cast_pos.mpr (hp'.trans_le (le_syl p m))))
  · rw [upperShape_sum hp]
    have h : (1 : ℝ) < syl p n := by exact_mod_cast (show 1 < syl p n from hp.trans (le_syl p n))
    exact lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos (one_pos.trans h) (sub_pos.mpr h)))

/-- The dichotomy records both equalities and both strict alternatives. -/
theorem joint_extremum {p n : ℕ} (hp : 2 ≤ p) (d : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ)) :
    (∀ i ≤ n, d i = upperShape p n i) ∨
      (p * (∏ i ∈ range (n+1), d i) < syl p n * (syl p n - 1) ∧
      1 / ((syl p n : ℝ) * ((syl p n : ℝ) - 1)) <
        (∑ i ∈ range (n+1), 1 / (d i : ℝ)) - 1 / (p : ℝ)) := by
  by_cases h : ∀ i ≤ n, d i = upperShape p n i
  · exact Or.inl h
  push_neg at h
  have hgap := sharp_excess_strict hp d hd hm hpre hgt h
  refine Or.inr ⟨?_, hgap⟩
  have hl (m) (h₁ : m ≤ n) :
      (∑ i ∈ range m, 1 / (d i : ℝ)) ≤ ∑ i ∈ range m, 1 / (upperShape p n i : ℝ) := by
    refine (strict_prefix_bound (show 0 < p by omega) d (n := m)
      (fun i hi => hd i (by omega)) (fun i hi => hm i (by omega))
      (fun i hi => hpre i (by omega))).trans_eq ?_
    rw [← greedy_sum (show 0 < p by omega)]
    exact sum_congr rfl fun i hi => by
      rw [upperShape, if_pos ((mem_range.mp hi).trans_le h₁)]
  have hc := compare_products_strict d _ hd (shape_admissible hp n).1 hm hl h
  have hpos : 0 ≤ (d n : ℝ) * ((∑ i ∈ range (n+1), 1 / (d i : ℝ)) -
      ∑ i ∈ range (n+1), 1 / (upperShape p n i : ℝ)) := by
    rw [upperShape_sum hp]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith only [hgap])
  have hdp : 0 < ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (prod_pos fun i hi => hd i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hlt := (lt_div_iff₀ hdp).mp ((le_add_of_nonneg_right hpos).trans_lt hc)
  rw [one_mul, Nat.cast_lt] at hlt
  rw [← shape_product]
  exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

end Splitting

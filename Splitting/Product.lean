import Splitting.Sharp

/-!
Product control at the first strict crossing. This is also a consequence of
Lagarias (arXiv:0712.3954), Proposition 3.1. Here it follows directly from
the weighted comparison with the exact Sylvester decomposition.
-/

noncomputable section
namespace Splitting
open Finset

/-- At a strict crossing the product falls strictly below the product
of the exact greedy decomposition of the same length. -/
theorem crossing_product {p n : ℕ} (hp : 2 ≤ p) (d : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (hm : ∀ i < n, d i ≤ d (i+1))
    (hpre : ∀ m ≤ n, (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ)) :
    p * (∏ i ∈ range (n+1), d i) < syl p n * syl p n := by
  have hp' : 0 < p := by omega
  let e (i : ℕ) := if i < n then syl p i + 1 else syl p n
  have hsn : 0 < syl p n := hp'.trans_le (le_syl p n)
  have he (i : ℕ) (_ : i ≤ n) : 0 < e i := by
    unfold e
    split <;> omega
  have hsum (m) (hm' : m ≤ n) :
      (∑ i ∈ range m, 1 / (e i : ℝ)) = 1 / (p : ℝ) - 1 / (syl p m : ℝ) := by
    rw [← greedy_sum hp']
    exact sum_congr rfl fun i hi => by
      dsimp [e]
      rw [if_pos ((mem_range.mp hi).trans_le hm')]
  have hprefix (m) (hm' : m ≤ n) : (∑ i ∈ range m, 1 / (d i : ℝ)) ≤
      ∑ i ∈ range m, 1 / (e i : ℝ) := by
    rw [hsum m hm']
    exact strict_prefix_bound hp' d (fun i hi => hd i (by omega))
      (fun i hi => hm i (by omega)) (fun i hi => hpre i (by omega))
  have hc := compare_products d e hd he hm hprefix
  have hlast : e n = syl p n := if_neg (lt_irrefl n)
  have heq : (∑ i ∈ range (n+1), 1 / (e i : ℝ)) = 1 / (p : ℝ) := by
    rw [sum_range_succ, hsum n le_rfl, hlast, sub_add_cancel]
  rw [heq] at hc
  have hpos := mul_pos (Nat.cast_pos (α := ℝ) |>.mpr (hd n le_rfl)) (sub_pos.mpr hgt)
  have hdp : 0 < ((∏ i ∈ range (n+1), d i : ℕ) : ℝ) := by
    exact_mod_cast prod_pos (fun i hi => hd i (Nat.le_of_lt_succ (mem_range.mp hi)))
  have hh := (lt_div_iff₀ hdp).mp ((lt_add_of_pos_right 1 hpos).trans_le hc)
  rw [one_mul] at hh
  have hnat : (∏ i ∈ range (n+1), d i) < ∏ i ∈ range (n+1), e i := by exact_mod_cast hh
  have hgreedy : (∏ i ∈ range n, e i) = ∏ i ∈ range n, (syl p i + 1) :=
    prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
  have h := Nat.mul_lt_mul_of_pos_left hnat hp'
  rw [prod_range_succ e, hgreedy, hlast, ← mul_assoc, greedy_prod] at h
  exact h

end Splitting

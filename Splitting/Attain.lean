import Splitting.Syl
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Sharpness for integer fillings. The last denominator overshoots the greedy
remainder by precisely one unit after clearing the common denominator.
-/

noncomputable section
namespace Splitting

open Finset

/-- Append the denominator one below the final greedy remainder denominator. -/
noncomputable def sharpChain (p n : ℕ) : Fin (n+1) → ℕ :=
  Fin.snoc (fun i : Fin n => syl p i.val + 1) (syl p n - 1)

private theorem large_last {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p < syl p n - 1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [syl_step]
    have h := le_syl p n
    have h' := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
    have h'' : p+1 < syl p n * (syl p n+1) := by nlinarith
    omega

/-- All variables are strictly larger than the starting denominator. -/
theorem sharp_gt {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∀ i, p < sharpChain p n i := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sharpChain, Fin.snoc_last]
    exact large_last hp hn
  · rw [sharpChain, Fin.snoc_castSucc]
    exact Nat.lt_succ_of_le (le_syl p j.val)

/-- The product identity for the sharpness construction. -/
theorem sharp_product (p n : ℕ) :
    p * (∏ i, sharpChain p n i) = syl p n * (syl p n - 1) := by
  unfold sharpChain
  rw [Fin.prod_snoc, ← mul_assoc, ← Finset.prod_range (fun i => syl p i + 1), greedy_prod]

/-- The exact excess above the reciprocal threshold. -/
theorem sharp_sum {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (∑ i, 1 / (sharpChain p n i : ℝ)) =
      1 / (p : ℝ) + 1 / ((syl p n : ℝ) * ((syl p n : ℝ) - 1)) := by
  have hs : 1 < (syl p n : ℝ) := by exact_mod_cast (show 1 < syl p n from hp.trans (le_syl p n))
  have h₁ : (syl p n : ℝ) ≠ 0 := by linarith
  have h₂ : (syl p n : ℝ) - 1 ≠ 0 := by linarith
  have h₃ : (p : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [sharpChain, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.sum_range (fun i => 1 / ((syl p i + 1 : ℕ) : ℝ)),
    greedy_sum (by omega : 0 < p) n, Nat.cast_sub (by have := le_syl p n; omega : 1 ≤ syl p n),
    Nat.cast_one]
  field_simp
  ring

private theorem cofactors_real {k : ℕ} (x : Fin k → ℕ) (hx : ∀ i, 0 < x i) :
    ((∑ i, ∏ j ∈ univ.erase i, x j : ℕ) : ℝ) =
      ((∏ i, x i : ℕ) : ℝ) * ∑ i, 1 / (x i : ℝ) := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi : (x i : ℝ) ≠ 0 := by exact_mod_cast (hx i).ne'
  rw [← Finset.prod_erase_mul univ x (mem_univ i), Nat.cast_mul,
    mul_assoc, mul_one_div, div_self hi, mul_one]

private theorem sharp_cofactors {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    p * (∑ i, ∏ j ∈ univ.erase i, sharpChain p n j) =
      (∏ i, sharpChain p n i) + 1 := by
  let P := ∏ i, sharpChain p n i
  have hx : ∀ i, 0 < sharpChain p n i := fun i =>
    lt_trans (by omega : 0 < p) (sharp_gt hp hn i)
  have hP : 0 < P := prod_pos fun i _ => hx i
  have h₁ : (p : ℝ) ≠ 0 := by positivity
  have h₂ : (P : ℝ) ≠ 0 := by positivity
  have h₃ : (p : ℝ) * P = (syl p n : ℝ) * ((syl p n : ℝ) - 1) := by
    rw [← Nat.cast_mul, show p * P = _ from sharp_product p n, Nat.cast_mul,
      Nat.cast_sub (by have := le_syl p n; omega : 1 ≤ syl p n), Nat.cast_one]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, cofactors_real _ hx, sharp_sum hp n, ← h₃]
  change (p : ℝ) * ((P : ℝ) * (1 / (p : ℝ) + 1 / ((p : ℝ) * (P : ℝ)))) = (P : ℝ) + 1
  field_simp
  ring

/-- The exact terminal equation at the bound, with the product equal to R+p. -/
theorem sharp_fill {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ c R : ℕ, c*p = R+1 ∧ p*(R+p) = syl p n*(syl p n-1) ∧
      (∏ i, sharpChain p n i) = R+p ∧ fill R c (sharpChain p n) := by
  let x := sharpChain p n
  let P := ∏ i, x i
  let Q := ∑ i, ∏ j ∈ univ.erase i, x j
  have hQ : p * Q = P + 1 := sharp_cofactors hp hn
  have hP : p < P := by
    let i := Fin.last n
    have hpos : 0 < ∏ j ∈ univ.erase i, x j :=
      prod_pos fun j _ => lt_trans (by omega : 0 < p) (sharp_gt hp hn j)
    change p < ∏ i, x i
    rw [← mul_prod_erase univ x (mem_univ i)]
    exact (sharp_gt hp hn i).trans_le (Nat.le_mul_of_pos_right _ hpos)
  have he : P-p+p = P := Nat.sub_add_cancel hP.le
  have ht : (Q-1)*p = P-p+1 := by
    rw [Nat.sub_mul, one_mul, mul_comm Q p, hQ]
    omega
  refine ⟨Q-1, P-p, ht, ?_, he.symm, ?_⟩
  · rw [he]
    exact sharp_product p n
  · change (Q-1)*P = 1 + (P-p)*Q
    apply Nat.mul_left_cancel (show 0 < p by omega)
    calc
      p * ((Q-1)*P) = ((Q-1)*p)*P := by ring
      _ = (P-p+1)*P := by rw [ht]
      _ = p + (P-p)*(P+1) := by nlinarith only [he]
      _ = p + (P-p)*(p*Q) := by rw [hQ]
      _ = p * (1 + (P-p)*Q) := by ring

/-- The bound occurs in the arithmetic progression of terminal ports. -/
theorem sharp_port {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ∃ c R : ℕ, c*p = R+1 ∧ p*(R+p) = syl p n*(syl p n-1) := by
  obtain ⟨c, R, ht, he, _, _⟩ := sharp_fill hp hn
  exact ⟨c, R, ht, he⟩

end Splitting

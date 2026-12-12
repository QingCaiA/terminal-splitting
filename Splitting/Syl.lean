import Splitting.Basic
import Mathlib.Data.Real.Basic

noncomputable section
namespace Splitting
open Finset

/-- Denominators of the remainders of the strict greedy expansion of 1/p. -/
noncomputable def syl (p : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) p (fun _ s => s * (s+1))

theorem syl_step (p n : ℕ) : syl p (n+1) = syl p n * (syl p n + 1) := rfl

theorem le_syl (p n : ℕ) : p ≤ syl p n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [syl_step]
    exact ih.trans (Nat.le_mul_of_pos_right _ (by omega))

/-- The reciprocal expansion up to a strict greedy remainder. -/
theorem greedy_sum {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (∑ i ∈ range n, 1 / ((syl p i + 1 : ℕ) : ℝ)) =
      1 / (p : ℝ) - 1 / (syl p n : ℝ) := by
  induction n with
  | zero => simp [syl]
  | succ n ih =>
    have hs : 0 < (syl p n : ℝ) := by exact_mod_cast hp.trans_le (le_syl p n)
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp
    rw [sum_range_succ, ih, syl_step, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

theorem greedy_prod (p n : ℕ) :
    p * (∏ i ∈ range n, (syl p i + 1)) = syl p n := by
  induction n with
  | zero => simp [syl]
  | succ n ih => rw [prod_range_succ, ← mul_assoc, ih, syl_step]

end Splitting

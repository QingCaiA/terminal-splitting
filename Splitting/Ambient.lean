import Splitting.Syl
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-!
An ambient terminal parameter coming from Wang's ten-prime example.
All arithmetic certificates below are checked by the kernel.
-/

noncomputable section
namespace Splitting

open Finset

/-- Binary powering with an explicit bound on the exponent length. -/
private noncomputable def modPower (a m : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ recPower n => (recPower (n / 2) ^ 2 * a ^ (n % 2)) % m)

private lemma power_step (a m t n : ℕ) :
    modPower a m (t+1) n = (modPower a m t (n / 2) ^ 2 * a ^ (n % 2)) % m := rfl

private lemma modPower_cast (a m t n : ℕ) (hn : n < 2^t) :
    (modPower a m t n : ZMod m) = (a : ZMod m)^n := by
  induction t generalizing n with
  | zero =>
    have h : n = 0 := by rw [pow_zero] at hn; omega
    simp [h, modPower]
  | succ t ih =>
    rw [pow_succ] at hn
    rw [power_step, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih (n / 2) (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega

private lemma modPower_test (a m t n : ℕ) (hn : n < 2^t) :
    ((a : ZMod m)^n = 1) ↔ modPower a m t n % m = 1 % m := by
  rw [← modPower_cast a m t n hn, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']

/-- Lucas certificate for the largest prime in Wang's example. -/
theorem wang_large_prime : Nat.Prime 5998279018951962403 := by
  refine lucas_primality _ ((3 : ℕ) : ZMod 5998279018951962403) ?_ ?_
  · rw [modPower_test _ _ 64 _ (by decide)]
    decide +kernel
  · intro q hq hdiv
    rw [show 5998279018951962403 - 1 = 2 * 3 * 11 * 17 * 101 * 157 * 1979 * 10093 * 16879 by decide] at hdiv
    simp only [hq.dvd_mul, or_assoc,
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 157),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1979),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 10093),
      Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 16879)] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [Ne, modPower_test _ _ 64 _ (by decide)] <;> decide +kernel

/-- In the ten-prime example, remove 11.  The remaining nine primes
have product R and arithmetic derivative R-c. -/
noncomputable def wangFactors : Finset ℕ :=
  {2, 3, 17, 101, 157, 1979, 10093, 16879, 5998279018951962403}

noncomputable def wangR : ℕ := 3270850108109028775871588536888506546

noncomputable def wangC : ℕ := 297350009828093525079235321535318777

theorem wang_ambient :
    wangR * 11 = 35979351189199316534587473905773572006 ∧
    Nat.Prime 11 ∧ 11 ∉ wangFactors ∧ wangFactors.card = 9 ∧
    (∀ q ∈ wangFactors, Nat.Prime q) ∧ (∏ q ∈ wangFactors, q) = wangR ∧
    wangC + (∑ q ∈ wangFactors, ∏ j ∈ wangFactors.erase q, j) = wangR ∧
    wangC * 11 = wangR + 1 ∧
    syl 11 4 * (syl 11 4 - 1) < 11 * (wangR + 11) := by
  have hprime : ∀ q ∈ wangFactors, Nat.Prime q := by
    intro q hq
    simp only [wangFactors, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact wang_large_prime | norm_num
  have hprod : (∏ q ∈ wangFactors, q) = wangR := by norm_num [wangFactors, wangR]
  refine ⟨by decide, by norm_num, by decide, by decide, hprime, hprod, ?_, by decide, by decide⟩
  have hco (q) (hq : q ∈ wangFactors) : (∏ j ∈ wangFactors.erase q, j) = wangR / q := by
    rw [← hprod, ← prod_erase_mul wangFactors (fun j => j) hq,
      Nat.mul_div_cancel _ (hprime q hq).pos]
  rw [sum_congr rfl hco]
  norm_num [wangFactors, wangR, wangC]

end Splitting

import Splitting.Rigidity

/-!
The integer endpoint requires the entry p+1. Excluding that entry removes
one complete step in the arithmetic progression of terminal ports.
-/

noncomputable section
namespace Splitting

open Finset

/-- A one-step improvement for any filling omitting the successor of p. -/
theorem bound_of_omit_successor {p n R c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (ht : c*p = R+1) (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i)
    (hf : fill R c x) (homit : ∀ i, x i ≠ p+1) :
    p*(R+2*p) ≤ syl p n*(syl p n-1) := by
  have hne : p*(R+p) ≠ syl p n*(syl p n-1) := by
    intro he
    have h := sharp_rigidity hp hn ht x hx hf he
    let j : Fin n := ⟨0,hn⟩
    apply homit (Tuple.sort x j.castSucc)
    change (x ∘ Tuple.sort x) j.castSucc = p+1
    rw [h, sharpChain, Fin.snoc_castSucc]
    rfl
  have hlt := lt_of_le_of_ne (optimal_bound hp hn ht x hx hf) hne
  obtain ⟨a,b,hab,he⟩ := sharp_port hp hn
  rw [← he] at hlt ⊢
  have hRb := Nat.lt_of_mul_lt_mul_left hlt
  have hca : c*p < a*p := by rw [ht, hab]; omega
  have hstep := Nat.mul_le_mul_right p (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right hca))
  rw [Nat.succ_mul, ht, hab] at hstep
  exact Nat.mul_le_mul_left _ (by omega)

/-- When p is an odd prime, prime entries automatically omit p+1. -/
theorem prime_bound {p n R c : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 1 ≤ n)
    (ht : c*p = R+1) (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i)
    (hf : fill R c x) (hpr : ∀ i, (x i).Prime) :
    p*(R+2*p) ≤ syl p n*(syl p n-1) := by
  refine bound_of_omit_successor hp.two_le hn ht x hx hf ?_
  intro i he
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  have hd : 2 ∣ x i := ⟨a+1, by omega⟩
  have htwo := (Nat.dvd_prime_two_le (hpr i) (by decide : 2 ≤ 2)).mp hd
  omega

end Splitting

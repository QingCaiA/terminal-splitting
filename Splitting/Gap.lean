import Splitting.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
A uniform obstruction for fixed length.  The denominators can be arbitrary
integers greater than the terminal parameter.  No primality or distinctness
assumptions are used.
-/

noncomputable section
namespace Splitting

open Finset

variable {k : ℕ}

private noncomputable def cofactorSum (x : Fin k → ℕ) (s : Finset (Fin k)) : ℕ :=
  ∑ i ∈ s, ∏ j ∈ s.erase i, x j

private lemma cofactorSum_union (x : Fin k → ℕ) (s t : Finset (Fin k))
    (h : Disjoint s t) :
    cofactorSum x (s ∪ t) =
      cofactorSum x s * (∏ i ∈ t, x i) + (∏ i ∈ s, x i) * cofactorSum x t := by
  unfold cofactorSum
  rw [sum_union h, sum_mul, mul_sum]
  congr 1
  · refine sum_congr rfl ?_
    intro i hi
    rw [erase_union_distrib, erase_eq_of_not_mem (disjoint_left.mp h hi),
      prod_union (h.mono_left (erase_subset i s))]
  · refine sum_congr rfl ?_
    intro i hi
    rw [erase_union_distrib, erase_eq_of_not_mem (disjoint_right.mp h hi),
      prod_union (h.mono_right (erase_subset i t))]

private lemma large_product {p : ℕ} (hp : 0 < p) (x : Fin k → ℕ)
    (hx : ∀ i, p < x i) (s : Finset (Fin k)) (hs : s.Nonempty) :
    p < ∏ i ∈ s, x i := by
  obtain ⟨a, ha⟩ := hs
  rw [← mul_prod_erase s x ha]
  have hpos : 0 < ∏ i ∈ s.erase a, x i :=
    prod_pos fun i _ => hp.trans (hx i)
  exact (hx a).trans_le (Nat.le_mul_of_pos_right _ hpos)

/-- If a subproduct is still at most R, the reciprocal sum on the
remaining factors is strictly greater than 1/(pP).  P and T are the two
products, and S and U their respective sums of cofactors. -/
private lemma residual_gap {p R c P T S U : ℕ} (hp : 0 < p) (ht : c*p = R+1)
    (hwhole : p < P*T) (hsmall : P ≤ R) (hneq : S = 1 → P ≠ p)
    (h : c*(P*T) = 1 + R*(S*T + P*U)) :
    T < p*P*U := by
  have heq : (R+1)*(P*T) = p*(1 + R*(S*T + P*U)) := by
    rw [← ht, ← h]
    ring
  have hstrict : p*S < P := by
    rcases lt_trichotomy (p*S) P with hlt | hsame | hgt
    · exact hlt
    · -- An exact subrepresentation would force its numerator S to divide 1.
      have hd : S ∣ P := ⟨p, by rw [← hsame, mul_comm]⟩
      have hd' : S ∣ R*(S*T + P*U) :=
        dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)) _
      have hs : S ∣ 1 + R*(S*T + P*U) := by
        rw [← h]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _
      have h1 := Nat.dvd_one.mp ((Nat.dvd_add_left hd').mp hs)
      exact (hneq h1 (by rw [← hsame, h1, mul_one])).elim
    · have hstep := Nat.mul_le_mul_left R (Nat.mul_le_mul_right T
        (show P + 1 ≤ p*S from hgt))
      linarith only [hp, heq, hstep, Nat.mul_le_mul_right T hsmall, Nat.zero_le (p*R*P*U)]
  by_contra hbad
  have hstep := Nat.mul_le_mul_left R (Nat.mul_le_mul_right T
    (show p*S + 1 ≤ P from hstrict))
  linarith only [hwhole, heq, hstep, Nat.mul_le_mul_left R (le_of_not_gt hbad)]

private lemma next_small_factor (x : Fin k → ℕ) (t : Finset (Fin k))
    (hk : 0 < k) {p P : ℕ}
    (h : (∏ i ∈ t, x i) < p*P*cofactorSum x t) :
    ∃ i ∈ t, x i < k*p*P := by
  by_contra hbad
  have hterm (i) (hi : i ∈ t) : k*p*P * (∏ j ∈ t.erase i, x j) ≤ ∏ j ∈ t, x j := by
    have hle : k*p*P ≤ x i := le_of_not_gt fun hlt => hbad ⟨i, hi, hlt⟩
    exact (Nat.mul_le_mul_right _ hle).trans_eq (mul_prod_erase t x hi)
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_const, smul_eq_mul] at hsum
  have hcard : t.card ≤ k := by simpa using card_le_univ t
  have hh : k*(p*P*cofactorSum x t) ≤ k*(∏ i ∈ t, x i) := by
    unfold cofactorSum
    rw [← mul_assoc, ← mul_assoc]
    exact hsum.trans (Nat.mul_le_mul_right _ hcard)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left h hk)) hh

private lemma square_step (b n : ℕ) :
    b * b^(2^n-1) * b^(2^n-1) = b^(2^(n+1)-1) := by
  have hpos : 0 < 2^n := by positivity
  have he : 2^(n+1)-1 = 1+(2^n-1)+(2^n-1) := by rw [pow_succ]; omega
  rw [he, pow_add, pow_add, pow_one]

/-- A terminal filling by k integers strictly above p forces
R < (kp)^(2^k-1).  In particular the obstruction persists when primality
and distinctness are both dropped. -/
theorem gap_bound {k p R c : ℕ} (hp : 0 < p) (hk : 2 ≤ k) (ht : c*p = R+1)
    (x : Fin k → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x) :
    R < (k*p)^(2^k-1) := by
  have hk' : 0 < k := by omega
  have hbase : 0 < k*p := Nat.mul_pos hk' hp
  let good := (univ : Finset (Finset (Fin k))).filter fun s =>
    (∏ i ∈ s, x i) ≤ (k*p)^(2^s.card-1)
  have hne : good.Nonempty := ⟨∅, by simp [good]⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image good Finset.card hne
  have hb := (mem_filter.mp hs).2
  have hcard : s.card ≤ k := by simpa using card_le_univ s
  by_contra hbad
  have hsmall : (∏ i ∈ s, x i) ≤ R :=
    hb.trans ((Nat.pow_le_pow_right hbase
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) hcard) 1)).trans
        (le_of_not_gt hbad))
  have hn : cofactorSum x s = 1 → (∏ i ∈ s, x i) ≠ p := by
    intro hs1
    by_cases h : s.Nonempty
    · exact ne_of_gt (large_product hp x hx s h)
    · simp [cofactorSum, not_nonempty_iff_eq_empty.mp h] at hs1
  have hwhole : p < (∏ i ∈ s, x i) * (∏ i ∈ sᶜ, x i) := by
    rw [← prod_union disjoint_compl_right, union_compl]
    exact large_product hp x hx univ ⟨⟨0, hk'⟩, mem_univ _⟩
  change c * (∏ i, x i) = 1 + R * cofactorSum x univ at hf
  rw [← union_compl s, prod_union disjoint_compl_right,
    cofactorSum_union x s sᶜ disjoint_compl_right] at hf
  have hgap := residual_gap hp ht hwhole hsmall hn hf
  obtain ⟨i, hi, hlt⟩ := next_small_factor x sᶜ hk' hgap
  have hi' := mem_compl.mp hi
  have hins : insert i s ∈ good := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [prod_insert hi', card_insert_of_not_mem hi', ← square_step]
    exact Nat.mul_le_mul (hlt.le.trans (Nat.mul_le_mul_left _ hb)) hb
  have hcontr := hmax (insert i s) hins
  rw [card_insert_of_not_mem hi'] at hcontr
  omega

end Splitting

import Splitting.Hypothesis
import Splitting.Ambient
import Splitting.Bound

/-! From the reciprocal equation in Erdős–Graham to a replacement obstruction. -/
noncomputable section
namespace Splitting
open Finset

def starts (A : Finset ℕ) (p : ℕ) : Prop :=
  (∀ q ∈ A, q.Prime) ∧ p.Prime ∧ p ∉ A ∧
  (∑ q ∈ A, 1 / (q : ℝ)) + 1 / (p : ℝ) +
    1 / (((∏ q ∈ A, q : ℕ) : ℝ) * p) = 1

def endsAt {k : ℕ} (A : Finset ℕ) (x : Fin k → ℕ) : Prop :=
  (∑ q ∈ A, 1 / (q : ℝ)) + (∑ i, 1 / (x i : ℝ)) +
    1 / (((∏ q ∈ A, q : ℕ) : ℝ) * ((∏ i, x i : ℕ) : ℝ)) = 1

private lemma cofactors {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ s, 0 < x i) :
    ((∑ i ∈ s, ∏ j ∈ s.erase i, x j : ℕ) : ℝ) =
      ((∏ i ∈ s, x i : ℕ) : ℝ) * ∑ i ∈ s, 1 / (x i : ℝ) := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h : (x i : ℝ) ≠ 0 := by exact_mod_cast (hx i hi).ne'
  rw [← prod_erase_mul s x hi, Nat.cast_mul, mul_assoc, mul_one_div, div_self h, mul_one]

private lemma one_step {A : Finset ℕ} {p : ℕ}
    (ha : ∀ q ∈ A, q.Prime) (hp : p.Prime) :
    ((∑ q ∈ A, 1 / (q : ℝ)) + 1 / (p : ℝ) +
      1 / (((∏ q ∈ A, q : ℕ) : ℝ) * p) = 1) ↔
    (∏ q ∈ A, q)*p = (∑ q ∈ A, ∏ j ∈ A.erase q, j)*p + ((∏ q ∈ A, q) + 1) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr : 0 < ((∏ q ∈ A, q : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (prod_pos fun i hi => (ha i hi).pos)
  rw [← Nat.cast_inj (R := ℝ) (m := (∏ q ∈ A, q)*p)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    cofactors A (fun i => i) (fun i hi => (ha i hi).pos)]
  rw [← mul_left_inj' (mul_pos hr hp').ne']
  rw [add_mul, add_mul, one_mul, one_div_mul_cancel (mul_pos hr hp').ne',
    mul_comm _ (p : ℝ), ← mul_assoc (1 / (p : ℝ)), one_div_mul_cancel hp'.ne', one_mul]
  constructor <;> intro h <;> linarith only [h]

theorem replacement_port {A : Finset ℕ} {p : ℕ} (h : starts A p) :
    ∃ c : ℕ, c + (∑ q ∈ A, ∏ j ∈ A.erase q, j) = ∏ q ∈ A, q ∧
      c*p = (∏ q ∈ A, q) + 1 ∧
      ∀ {k : ℕ} (x : Fin k → ℕ), (∀ i, 0 < x i) →
        (endsAt A x ↔ fill (∏ q ∈ A, q) c x) := by
  obtain ⟨ha,hp,_,he⟩ := h
  have he' := (one_step ha hp).mp he
  let R := ∏ q ∈ A, q
  let D := ∑ q ∈ A, ∏ j ∈ A.erase q, j
  change R*p = D*p + (R+1) at he'
  have hlt : D < R := Nat.lt_of_mul_lt_mul_right (by omega : D*p < R*p)
  let c := R - D
  have hcd : c + D = R := Nat.sub_add_cancel hlt.le
  have ht : c*p = R + 1 := by unfold c; rw [Nat.sub_mul]; omega
  refine ⟨c,hcd,ht,?_⟩
  intro k x hx
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP : 0 < ((∏ i, x i : ℕ) : ℝ) := Nat.cast_pos.mpr (prod_pos fun i _ => hx i)
  have heq := congrArg Nat.cast (α := ℕ) (β := ℝ) hcd
  rw [Nat.cast_add, show (D : ℝ) = _ from
    cofactors A (fun i => i) (fun i hi => (ha i hi).pos)] at heq
  change (c : ℝ) + (R : ℝ) * (∑ q ∈ A, 1 / (q : ℝ)) = R at heq
  unfold endsAt fill
  rw [← Nat.cast_inj (R := ℝ) (m := c * ∏ i, x i)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    cofactors univ x (fun i _ => hx i)]
  rw [← mul_left_inj' (mul_pos hr hP).ne']
  unfold R at *
  rw [add_mul, one_div_mul_cancel (mul_pos hr hP).ne', one_mul]
  constructor <;> intro e <;> linarith only [e, congrArg (· * ((∏ i, x i : ℕ) : ℝ)) heq]

theorem replacement_bound {A : Finset ℕ} {p n : ℕ} (h : starts A p) (hn : 1 ≤ n)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (he : endsAt A x) :
    p*((∏ q ∈ A, q)+p) ≤ syl p n * (syl p n-1) := by
  obtain ⟨_,_,ht,heq⟩ := replacement_port h
  exact optimal_bound h.2.1.two_le hn ht x hx ((heq x fun i => h.2.1.pos.trans (hx i)).mp he)

theorem sharp_obstruction {p R c : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : c*p=R+1) (hb : syl p 4 * (syl p 4 - 1) < p * (R + p)) :
    Obstruction R c p := by
  apply obstruction_of_noIntegers hp hp3 ht
  rintro ⟨x,hx,hf⟩
  exact (not_le_of_gt hb) (optimal_bound hp.two_le (by decide : 1 ≤ 4) ht x hx hf)

theorem wang_obstruction : Obstruction wangR wangC 11 := by
  obtain ⟨_,hp,_,_,_,_,_,ht,hb⟩ := wang_ambient
  exact sharp_obstruction hp (by decide) ht hb

theorem wang_replacement :
    starts wangFactors 11 ∧
    ¬ ∃ x : Fin 5 → ℕ, (∀ i, 11 < x i) ∧ endsAt wangFactors x := by
  obtain ⟨_,hp,hn,_,ha,hR,hD,ht,hb⟩ := wang_ambient
  have h : starts wangFactors 11 := by
    refine ⟨ha,hp,hn,(one_step ha hp).mpr ?_⟩
    rw [hR]
    linarith
  refine ⟨h, ?_⟩
  rintro ⟨x,hx,he⟩
  have hb' := replacement_bound h (by decide : 1 ≤ 4) x hx he
  rw [hR] at hb'
  exact (not_le_of_gt hb) hb'

end Splitting

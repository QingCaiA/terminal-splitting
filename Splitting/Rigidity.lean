import Splitting.Bound
import Splitting.Extrema

/-!
Uniqueness in the integer problem, with the tuple written in nondecreasing order.
-/

noncomputable section
namespace Splitting

open Finset

private theorem product_minimum {p n R c : ℕ} (hp : 2 ≤ p) (ht : c*p = R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x) :
    R+p ≤ ∏ i, x i := by
  let P := ∏ i, x i
  let S := ∑ i, ∏ j ∈ univ.erase i, x j
  have hP : p < P := by
    have hpos : 0 < ∏ j ∈ univ.erase (Fin.last n), x j :=
      prod_pos (fun j _ => lt_trans (by omega : 0 < p) (hx j))
    unfold P
    rw [← mul_prod_erase univ x (mem_univ (Fin.last n))]
    exact (hx _).trans_le (Nat.le_mul_of_pos_right _ hpos)
  have h : R*P + P = p + R*(p*S) := by
    calc
      _ = (R+1)*P := by ring
      _ = p*(c*P) := by rw [← ht]; ring
      _ = p*(1+R*S) := by rw [show c*P = 1+R*S from hf]
      _ = _ := by ring
  have hstep : P < p*S := Nat.lt_of_mul_lt_mul_left (a := R) (by omega)
  have hle := Nat.mul_le_mul_left R (show P+1 ≤ p*S from hstep)
  change R+p ≤ P
  linarith only [h, hle]

private theorem upperShape_fin (p n : ℕ) (i : Fin (n+1)) :
    upperShape p n i.val = sharpChain p n i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [sharpChain, Fin.snoc_last, upperShape, Fin.val_last, if_neg (lt_irrefl n)]
  · rw [sharpChain, Fin.snoc_castSucc]
    change upperShape p n j.val = _
    rw [upperShape, if_pos j.isLt]

private theorem ordered_rigidity_core {p n R c : ℕ} (hp : 2 ≤ p) (ht : c*p = R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hm : Monotone x) (hf : fill R c x)
    (he : p*(R+p) = syl p n*(syl p n-1))
    (hgt : 1 / (p : ℝ) < ∑ i, 1 / (x i : ℝ))
    (hsub : ∀ s : Finset (Fin (n+1)), s ≠ univ → (∑ i ∈ s, 1 / (x i : ℝ)) < 1 / (p : ℝ)) :
    x = sharpChain p n := by
  let d (i : ℕ) := if h : i < n+1 then x ⟨i,h⟩ else 0
  have heq (i : Fin (n+1)) : d i.val = x i := dif_pos i.isLt
  have hd (i) (hi : i ≤ n) : 0 < d i := by
    rw [show d i = x ⟨i, by omega⟩ from heq ⟨i, by omega⟩]
    exact lt_trans (by omega : 0 < p) (hx _)
  have hm' (i) (hi : i < n) : d i ≤ d (i+1) := by
    rw [show d i = x ⟨i, by omega⟩ from heq ⟨i, by omega⟩,
      show d (i+1) = x ⟨i+1, by omega⟩ from heq ⟨i+1, by omega⟩]
    exact hm (show i ≤ i+1 by omega)
  have hprefix (m) (hmn : m ≤ n) : (∑ i ∈ range m, 1 / (d i : ℝ)) < 1 / (p : ℝ) := by
    let s := univ.filter fun i : Fin (n+1) => i.val < m
    have hs : s ≠ univ := by
      intro h
      have hi : Fin.last n ∈ s := h.symm ▸ mem_univ _
      have hlt := (mem_filter.mp hi).2
      rw [Fin.val_last] at hlt
      omega
    refine lt_of_eq_of_lt ?_ (hsub s hs)
    symm
    refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ hij => Fin.ext hij) ?_ ?_
    · intro i hi
      have him := mem_range.mp hi
      exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, him⟩, rfl⟩
    · intro i _
      rw [heq i]
  have hgt' : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ) := by
    rw [Finset.sum_range (fun i => 1 / (d i : ℝ))]
    simpa only [heq] using hgt
  rcases joint_extremum hp d hd hm' hprefix hgt' with heq' | ⟨hlt,_⟩
  · funext i
    rw [← heq i, heq' i.val (Nat.le_of_lt_succ i.isLt), upperShape_fin]
  · rw [Finset.prod_range d, ← he] at hlt
    simp only [heq] at hlt
    exact (not_lt_of_ge (Nat.mul_le_mul_left p (product_minimum hp ht x hx hf)) hlt).elim

/-- At the largest admissible R, the sorted integer tuple is unique. -/
theorem ordered_rigidity {p n R c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : c*p = R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hm : Monotone x) (hf : fill R c x)
    (he : p*(R+p) = syl p n*(syl p n-1)) : x = sharpChain p n :=
  ordered_rigidity_core hp ht x hx hm hf he (filling_excess hp ht x hx hf).1
    (prefix_below hp hn ht x hx hf he)

/-- Reindexing preserves fillings over any commutative semiring. -/
theorem fill_reindex {ι κ A : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [CommSemiring A] {R c : A} {x : ι → A}
    (hf : fill R c x) (e : κ ≃ ι) : fill R c (x ∘ e) := by
  have hterm (i : κ) : (∏ j ∈ univ.erase i, (x ∘ e) j) =
      ∏ j ∈ univ.erase (e i), x j := by
    refine prod_equiv e ?_ (fun _ _ => rfl)
    intro j
    simp [mem_erase]
  unfold fill
  rw [show (∏ i, (x ∘ e) i) = ∏ i, x i from Equiv.prod_comp e x]
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun i => ∏ j ∈ univ.erase i, x j)]
  exact hf

/-- Sorting any extremal tuple gives the same explicit chain. -/
theorem sharp_rigidity {p n R c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : c*p = R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x)
    (he : p*(R+p) = syl p n*(syl p n-1)) : x ∘ Tuple.sort x = sharpChain p n :=
  ordered_rigidity hp hn ht (x ∘ Tuple.sort x) (fun i => hx (Tuple.sort x i)) (Tuple.monotone_sort x)
    (fill_reindex hf _) he

end Splitting

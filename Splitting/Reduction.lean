import Splitting.Application

/-!
Independent restatement of the two inputs to the last reduction in
lefttosolve2/open-math-agents, commit b7a628a8df4f5635c98d047886b3b743d886a209,
Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.
We retain index 4 and the summand order of that reduction.
-/
noncomputable section
namespace Splitting

def equation {K : Type} [CommSemiring K] (R c : K) (x : Fin 5 → K) : Prop :=
  c * (∏ i, x i) = R * (∑ i, ∏ j ∈ Finset.univ.erase i, x j) + 1

private lemma balance {K : Type} [CommSemiring K] {R c : K} {x : Fin 5 → K} :
    equation R c x ↔ fill R c x := by
  unfold equation fill
  rw [add_comm]

def witnesses (R c p : ℕ) : Prop :=
  ∀ B : ℝ, ∃ x : X, (∀ i, (p : ℝ) < x i) ∧ B < x 4 ∧ equation (R : ℝ) (c : ℝ) x

def H1 : Prop :=
  ∀ R c p : ℕ, 4 < R → 3 < p → c*p = R+1 → witnesses R c p

def H2 : Prop :=
  ∀ R c p : ℕ, 4 < R → 3 < p → p.Prime → c*p = R+1 → witnesses R c p →
    (∀ q : ℕ, q.Prime → ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧
      equation (R : ZMod q) (c : ZMod q) x) →
    ∃ x : Fin 5 → ℕ, Function.Injective x ∧ (∀ i, (x i).Prime) ∧
      (∀ i, p < x i) ∧ equation R c x

theorem real_input : H1 := by
  intro R c p hr hp ht B
  have hr' : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨a,_,_,hu⟩ := real_five (c := (c : ℝ)) hr' hp' (by exact_mod_cast ht)
  obtain ⟨x,hx,i,hi⟩ := hu B
  obtain ⟨hpos,hfill⟩ := connectedComponentIn_subset _ _ hx
  refine ⟨x ∘ Equiv.swap 4 i,fun j => hpos (Equiv.swap 4 i j),?_,
    balance.mpr (fill_reindex hfill (Equiv.swap 4 i))⟩
  simpa using hi

theorem no_prime_input : ¬ H2 := by
  intro h
  obtain ⟨hp,hp3,ht,_,hl,_,hn⟩ := wang_obstruction
  have hloc (q : ℕ) (hq : q.Prime) : ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧
      equation (wangR : ZMod q) (wangC : ZMod q) x := by
    obtain ⟨x,hx,hf⟩ := hl q hq
    exact ⟨x,hx,balance.mpr hf⟩
  obtain ⟨x,_,_,hx,hf⟩ := h wangR wangC 11 (by decide) hp3 hp ht
    (real_input _ _ _ (by decide) hp3 ht) hloc
  exact hn ⟨x,hx,balance.mp hf⟩

end Splitting

import Splitting.Local
import Splitting.Real
import Splitting.Gap

/-! The two ambient spaces for the maximal connected component in §19. -/
noncomputable section
namespace Splitting

def LocalCondition (R c : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧
    fill (R : ZMod q) (c : ZMod q) x

def AllModuli (R c : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ x : Fin 5 → ZMod m, (∀ i, IsUnit (x i)) ∧
    fill (R : ZMod m) (c : ZMod m) x

def PrimePoint (R c p : ℕ) (S : Set X) : Prop :=
  ∃ x : Fin 5 → ℕ, (∀ i, p < x i) ∧ (∀ i, (x i).Prime) ∧
    Function.Injective x ∧ fill R c x ∧ (fun i => (x i : ℝ)) ∈ S

def NoIntegers (R c p : ℕ) : Prop :=
  ¬ ∃ x : Fin 5 → ℕ, (∀ i, p < x i) ∧ fill R c x

def Hypothesis19_2 : Prop :=
  ∀ R c p : ℕ, p.Prime → 3 < p → c*p = R+1 →
    ∀ x ∈ locus R c p, let S := connectedComponentIn (locus R c p) x
    SmoothGraph S → (∀ b : ℝ, ∃ y ∈ S, ∃ i, b < y i) →
    LocalCondition R c → PrimePoint R c p S

def FullHypothesis : Prop :=
  ∀ R c p : ℕ, p.Prime → 3 < p → c*p = R+1 →
    ∀ x ∈ locus R c 0, let S := connectedComponentIn (locus R c 0) x
    (∀ y ∈ S, ∀ i, (p : ℝ) < y i) → SmoothGraph S →
    (∀ b : ℝ, ∃ y ∈ S, ∃ i, b < y i) →
    LocalCondition R c → PrimePoint R c p S

def Obstruction (R c p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ c*p = R+1 ∧ AboveComponent R c p ∧
    LocalCondition R c ∧ AllModuli R c ∧ NoIntegers R c p

private lemma pos_R {p R c : ℕ} (hp : 3 < p) (ht : c*p = R+1) : 1 ≤ R := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at ht; omega)
  have := Nat.le_mul_of_pos_left p hc
  omega

theorem obstruction_of_noIntegers {p R c : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : c*p = R+1) (h : NoIntegers R c p) : Obstruction R c p := by
  refine ⟨hp, hp3, ht, real_five ?_ ?_ ?_, local_five hp hp3 ht,
    local_five_all_moduli (hp.odd_of_ne_two (by omega)) ht, h⟩
  · exact_mod_cast pos_R hp3 ht
  · exact_mod_cast hp.pos
  · exact_mod_cast ht

theorem obstruction_refutes {p R c : ℕ} (h : Obstruction R c p) : ¬ Hypothesis19_2 := by
  rintro hyp
  obtain ⟨hp,hp3,ht,⟨x,hx,hs,hu⟩,hl,_,hno⟩ := h
  obtain ⟨y,hy,_,_,hf,_⟩ := hyp R c p hp hp3 ht x hx hs hu hl
  exact hno ⟨y,hy,hf⟩

theorem large_obstruction {p R c : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (ht : c*p = R+1) (hb : (5*p)^31 ≤ R) : Obstruction R c p := by
  apply obstruction_of_noIntegers hp hp3 ht
  rintro ⟨x, hx, hf⟩
  exact (not_lt_of_ge hb) (gap_bound hp.pos (by decide : 2 ≤ 5) ht x hx hf)

theorem arbitrarily_large (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (B : ℕ) :
    ∃ R c : ℕ, B < R ∧ Obstruction R c p := by
  let c := (5*p)^31 + B + 2
  have h : c ≤ c*p := Nat.le_mul_of_pos_right _ hp.pos
  unfold c at h
  refine ⟨c*p - 1,c,?_,large_obstruction hp hp3 ?_ ?_⟩ <;> unfold c <;> omega

theorem not_hypothesis19_2 : ¬ Hypothesis19_2 := by
  obtain ⟨_,_,_,h⟩ := arbitrarily_large 5 (by decide) (by decide) 0
  exact obstruction_refutes h

theorem full_hypothesis_vacuous : FullHypothesis := by
  intro R c p hp hp3 ht x hx
  dsimp only
  intro hall
  have hr : 0 < (R : ℝ) := by exact_mod_cast (pos_R hp3 ht : 0 < R)
  obtain ⟨z,hz,eq⟩ := full_component_hits_wall hr
    (by exact_mod_cast hp.pos : 0 < (p : ℝ)) (by exact_mod_cast ht) hx
  exact (ne_of_gt (hall z hz 1) eq).elim

end Splitting

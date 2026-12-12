import Splitting.Replacement
import Splitting.Prime

/-! The ambient-only restriction and a direct bound for prime replacements. -/
noncomputable section
namespace Splitting

def Ambient (R c p : ℕ) : Prop :=
  ∃ A : Finset ℕ, (∀ q ∈ A, q.Prime) ∧ p ∉ A ∧
    (∏ q ∈ A, q) = R ∧ c + (∑ q ∈ A, ∏ j ∈ A.erase q, j) = R

/-- Hypothesis 19.2 limited to squarefree ambient terminals with R > 4. -/
def AmbientHypothesis : Prop :=
  ∀ R c p : ℕ, p.Prime → 3 < p → c*p = R+1 → 4 < R → Ambient R c p →
    ∀ x ∈ locus R c p, let S := connectedComponentIn (locus R c p) x
    SmoothGraph S → (∀ b : ℝ, ∃ y ∈ S, ∃ i, b < y i) →
    LocalCondition R c → PrimePoint R c p S

theorem not_ambient_hypothesis : ¬ AmbientHypothesis := by
  intro h
  obtain ⟨_,_,hn,_,hpr,hprod,hco,_,_⟩ := wang_ambient
  obtain ⟨hp,hp3,ht,⟨x,hx,hs,hu⟩,hl,_,hno⟩ := wang_obstruction
  have ha : Ambient wangR wangC 11 := ⟨wangFactors,hpr,hn,hprod,hco⟩
  obtain ⟨y,hy,_,_,hf,_⟩ := h wangR wangC 11 hp hp3 ht (by decide) ha x hx hs hu hl
  exact hno ⟨y,hy,hf⟩

theorem prime_replacement_bound {A : Finset ℕ} {p n : ℕ} (h : starts A p) (hp : 2 < p)
    (hn : 1 ≤ n) (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i)
    (hpr : ∀ i, (x i).Prime) (he : endsAt A x) :
    p*((∏ q ∈ A, q)+2*p) ≤ syl p n * (syl p n-1) := by
  obtain ⟨_,_,ht,heq⟩ := replacement_port h
  exact prime_bound h.2.1 hp hn ht x hx ((heq x fun i => h.2.1.pos.trans (hx i)).mp he) hpr

end Splitting

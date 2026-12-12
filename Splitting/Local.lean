import Splitting.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Induction

/-!
Unit solutions of the five-variable equation. Two cancelling pairs give a
solution away from the odd cofactor p. At a prime dividing p, one of the
two linear coefficients c ± 2R is invertible. Finally use the CRT.
-/

noncomputable section
namespace Splitting

private theorem five_eval {A : Type} [CommRing A] (R c a b d e z : A) :
    fill R c ![a,b,d,e,z] ↔
      c * (a*b*d*e*z) = 1 + R * (b*d*e*z + a*d*e*z + a*b*e*z + a*b*d*z + a*b*d*e) := by
  unfold fill
  rw [Fin.prod_univ_five, Fin.sum_univ_five]
  have h (i : Fin 5) : ∏ j ∈ Finset.univ.erase i, ![a,b,d,e,z] j =
      ∏ j : Fin 5, if j = i then 1 else ![a,b,d,e,z] j := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp only [ite_true, mul_one]
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  simp [h, Fin.prod_univ_five]

private theorem last_unit {A : Type} [CommRing A] {d n : A}
    (hd : IsUnit d) (hn : IsUnit n) : ∃ z, IsUnit z ∧ d*z = n := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hd
  have hu' : IsUnit u := isUnit_iff_exists_inv.mpr ⟨d, by rw [mul_comm, hu]⟩
  exact ⟨u*n, hu'.mul hn, by rw [← mul_assoc, hu, one_mul]⟩

private theorem five_sign_solve {A : Type} [CommRing A] {R c : A}
    (hn : IsUnit (R-1)) (hd : IsUnit (c-2*R) ∨ IsUnit (c+2*R)) :
    ∃ x : Fin 5 → A, (∀ i, IsUnit (x i)) ∧ fill R c x := by
  rcases hd with h | h
  · obtain ⟨z, hz, he⟩ := last_unit h hn
    refine ⟨![1,1,1,-1,z], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hz]
    · rw [five_eval]
      linear_combination -he
  · obtain ⟨z, hz, he⟩ := last_unit h hn
    refine ⟨![-1,-1,-1,1,z], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hz]
    · rw [five_eval]
      linear_combination -he

private theorem unit_of_reduction {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0)
    (x : ZMod (q^k)) (h : ZMod.castHom (dvd_pow_self q hk) (ZMod q) x ≠ 0) :
    IsUnit x := by
  haveI : NeZero (q^k) := ⟨pow_ne_zero _ hq.ne_zero⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, Ne, ZMod.natCast_zmod_eq_zero_iff_dvd] at h
  exact (ZMod.isUnit_iff_coprime _ _).mpr (hq.coprime_pow_of_not_dvd h)

/-- Local unit solvability at every prime power, even for an odd composite cofactor. -/
theorem local_five_prime_pow {p R c : ℕ} (hp : Odd p) (ht : c*p = R+1)
    (q : ℕ) (hq : q.Prime) (k : ℕ) :
    ∃ x : Fin 5 → ZMod (q^k), (∀ i, IsUnit (x i)) ∧
      fill (R : ZMod (q^k)) (c : ZMod (q^k)) x := by
  by_cases hqp : q ∣ p
  · by_cases hk : k = 0
    · subst k
      haveI : Subsingleton (ZMod (q^0)) := by rw [pow_zero]; infer_instance
      exact ⟨fun _ => 1, fun _ => isUnit_one, Subsingleton.elim _ _⟩
    have hn2 : q ≠ 2 := by
      rintro rfl
      exact Nat.prime_two.coprime_iff_not_dvd.mp hp.coprime_two_left hqp
    have h2 : (2 : ZMod q) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_zmod_eq_zero_iff_dvd,
        Nat.dvd_prime_two_le Nat.prime_two hq.two_le]
      exact hn2
    have h4 : (4 : ZMod q) ≠ 0 := by
      rw [← Nat.cast_ofNat (R := ZMod q) (n := 4), Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
      intro hd
      exact hn2 ((Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp
        (hq.dvd_of_dvd_pow (n := 2) hd))
    have hR : (R : ZMod q) = -1 := by
      have h := congrArg (fun n : ℕ => (n : ZMod q)) ht
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hqp, mul_zero] at h
      exact eq_neg_of_add_eq_zero_left h.symm
    apply five_sign_solve
    · apply unit_of_reduction hq hk
      rw [map_sub, map_natCast, map_one, hR]
      intro h
      apply h2
      linear_combination -h
    · by_cases hm : (c : ZMod q) - 2*(R : ZMod q) ≠ 0
      · left
        apply unit_of_reduction hq hk
        simpa only [map_sub, map_natCast, map_mul, map_ofNat] using hm
      · right
        apply unit_of_reduction hq hk
        simp only [map_add, map_natCast, map_mul, map_ofNat, hR]
        rw [not_ne_iff, hR] at hm
        intro h
        apply h4
        linear_combination hm - h
  · have hu : IsUnit (p : ZMod (q^k)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (hq.coprime_pow_of_not_dvd hqp)
    refine ⟨![1,1,-1,-1,(p : ZMod (q^k))], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [hu]
    · rw [five_eval]
      have h := congrArg (fun n : ℕ => (n : ZMod (q^k))) ht
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
      linear_combination h

/-- The unit condition over every prime field in the terminal problem. -/
theorem local_five {p R c : ℕ} (hp : p.Prime) (hp3 : 3 < p) (ht : c*p = R+1)
    (q : ℕ) (hq : q.Prime) :
    ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧ fill (R : ZMod q) (c : ZMod q) x := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h := local_five_prime_pow (hp.odd_of_ne_two (by omega)) ht q hq 1
  rw [pow_one] at h
  obtain ⟨x, hu, he⟩ := h
  exact ⟨x, fun i => (hu i).ne_zero, he⟩

private theorem crt_pair {a b R c : ℕ} (hab : a.Coprime b)
    (ha : ∃ x : Fin 5 → ZMod a, (∀ i, IsUnit (x i)) ∧
      fill (R : ZMod a) (c : ZMod a) x)
    (hb : ∃ x : Fin 5 → ZMod b, (∀ i, IsUnit (x i)) ∧
      fill (R : ZMod b) (c : ZMod b) x) :
    ∃ x : Fin 5 → ZMod (a*b), (∀ i, IsUnit (x i)) ∧
      fill (R : ZMod (a*b)) (c : ZMod (a*b)) x := by
  obtain ⟨x, hx, fx⟩ := ha
  obtain ⟨y, hy, fy⟩ := hb
  let e := ZMod.chineseRemainder hab
  refine ⟨fun i => e.symm (x i,y i), fun i => ?_, ?_⟩
  · exact (Prod.isUnit_iff.mpr ⟨hx i,hy i⟩).map e.symm
  · unfold fill at *
    apply e.injective
    apply Prod.ext
    · change RingHom.fst (ZMod a) (ZMod b) (e _) =
        RingHom.fst (ZMod a) (ZMod b) (e _)
      simp only [map_prod, map_sum, map_add, map_mul, map_one, map_natCast,
        RingEquiv.apply_symm_apply]
      exact fx
    · change RingHom.snd (ZMod a) (ZMod b) (e _) =
        RingHom.snd (ZMod a) (ZMod b) (e _)
      simp only [map_prod, map_sum, map_add, map_mul, map_one, map_natCast,
        RingEquiv.apply_symm_apply]
      exact fy

/-- Unit solutions exist simultaneously modulo any finite collection of moduli,
in the sense that the modulus here can be any positive integer. -/
theorem local_five_all_moduli {p R c : ℕ} (hp : Odd p) (ht : c*p = R+1)
    (m : ℕ) (hm : 0 < m) :
    ∃ x : Fin 5 → ZMod m, (∀ i, IsUnit (x i)) ∧ fill (R : ZMod m) (c : ZMod m) x := by
  revert hm
  refine Nat.recOnPrimeCoprime (P := fun n => 0 < n →
    ∃ x : Fin 5 → ZMod n, (∀ i, IsUnit (x i)) ∧ fill (R : ZMod n) (c : ZMod n) x)
    (fun h => False.elim (by omega)) ?_ ?_ m
  · intro q k hq _
    exact local_five_prime_pow hp ht q hq k
  · intro a b ha hb hab h₁ h₂ _
    exact crt_pair hab (h₁ (by omega)) (h₂ (by omega))

end Splitting

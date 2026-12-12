import Splitting.Attain
import Splitting.Sharp
import Mathlib.Data.Fin.Tuple.Sort

/-!
A sharp bound on terminal ports. We sort the denominators and apply the
strict crossing estimate at the earliest crossing. Exact equality with
1/p on a subfamily is ruled out by the polynomial filling equation.
-/

noncomputable section
namespace Splitting

open Finset

private theorem clear_subsum {k : ℕ} (x : Fin k → ℕ) (hx : ∀ i, 0 < x i)
    (s : Finset (Fin k)) :
    ((∑ i ∈ s, ∏ j ∈ univ.erase i, x j : ℕ) : ℝ) =
      ((∏ i, x i : ℕ) : ℝ) * ∑ i ∈ s, 1 / (x i : ℝ) := by
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  have hi : (x i : ℝ) ≠ 0 := by exact_mod_cast (hx i).ne'
  rw [← Finset.prod_erase_mul univ x (mem_univ i), Nat.cast_mul,
    mul_assoc, mul_one_div, div_self hi, mul_one]

/-- No subfamily can sum exactly to 1/p in an integer filling above p. -/
theorem no_exact_subsum {k p R c : ℕ} (hp : 0 < p) (x : Fin k → ℕ)
    (hx : ∀ i, p < x i) (hf : fill R c x) (s : Finset (Fin k)) :
    (∑ i ∈ s, 1 / (x i : ℝ)) ≠ 1 / (p : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  intro he
  obtain ⟨i, hi⟩ : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at he
    exact (one_div_pos.mpr hp').ne he
  let P := ∏ i, x i
  let Q := fun i => ∏ j ∈ univ.erase i, x j
  have he' : p * (∑ i ∈ s, Q i) = P := by
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, clear_subsum x (fun j => hp.trans (hx j)) s, he]
    unfold P
    field_simp
  have hd : x i ∣ P := dvd_prod_of_mem x (mem_univ i)
  have hdc : x i ∣ ∑ j ∈ sᶜ, Q j := by
    apply dvd_sum
    intro j hj
    have hne : i ≠ j := fun h => (mem_compl.mp hj) (h ▸ hi)
    exact dvd_prod_of_mem x (mem_erase.mpr ⟨hne, mem_univ _⟩)
  have hsum : x i ∣ p * (∑ j, Q j) := by
    rw [← sum_add_sum_compl s Q, mul_add, he']
    exact dvd_add hd (dvd_mul_of_dvd_right hdc _)
  have hh : x i ∣ p + R * (p * ∑ j, Q j) := by
    change c * P = 1 + R * ∑ j, Q j at hf
    rw [show p + R * (p * ∑ j, Q j) = p * (1 + R * ∑ j, Q j) by ring, ← hf]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd c) p
  have hd' : x i ∣ p := (Nat.dvd_add_left (dvd_mul_of_dvd_right hsum R)).mp hh
  exact not_le_of_gt (hx i) (Nat.le_of_dvd hp hd')

theorem filling_excess {p n R c : ℕ} (hp : 2 ≤ p) (ht : c*p = R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x) :
    1 / (p : ℝ) < (∑ i, 1 / (x i : ℝ)) ∧
    (∑ i, 1 / (x i : ℝ)) - 1 / (p : ℝ) < 1 / ((p : ℝ)*R) := by
  have hp₀ : 0 < p := by omega
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ht; omega
  have hR : 0 < R := by have := Nat.le_mul_of_pos_left p hc; omega
  let P := ∏ i, x i
  have hP : p < P := by
    have hpos : 0 < ∏ j ∈ univ.erase (Fin.last n), x j :=
      prod_pos fun j _ => hp₀.trans (hx j)
    unfold P
    rw [← mul_prod_erase univ x (mem_univ (Fin.last n))]
    exact (hx _).trans_le (Nat.le_mul_of_pos_right _ hpos)
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp₀
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hPr : (p : ℝ) < P := by exact_mod_cast hP
  have hclear : ((∑ i, 1 / (x i : ℝ)) - 1 / (p : ℝ)) * ((p : ℝ)*R) * P =
      (P : ℝ) - p := by
    have hf' := congrArg (fun t : ℕ => (t : ℝ)) (show
      p * (c*P) = p * (1+R*(∑ i, ∏ j ∈ univ.erase i, x j)) from
      congrArg (p*·) hf)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      clear_subsum x (fun i => hp₀.trans (hx i)) univ] at hf'
    have ht' : (c : ℝ)*p = R+1 := by exact_mod_cast ht
    rw [sub_mul, ← mul_assoc (1 / (p : ℝ)), one_div_mul_cancel hpr.ne']
    have hh := congrArg (fun t : ℝ => t * (P : ℝ)) ht'
    dsimp only at hh
    unfold P at hf' hh ⊢
    linarith only [hf', hh]
  constructor
  · have h := mul_pos_iff_of_pos_right (hpr.trans hPr) |>.mp
      (hclear.symm ▸ sub_pos.mpr hPr)
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos hpr hRr)).mp h)
  · apply (lt_div_iff₀ (mul_pos hpr hRr)).mpr
    apply lt_of_mul_lt_mul_right _ (hpr.trans hPr).le
    rw [hclear, one_mul]
    exact sub_lt_self _ hpr

theorem weight_mono {p m n : ℕ} (hp : 2 ≤ p) (hmn : m ≤ n) :
    1 / ((syl p n : ℝ) * ((syl p n : ℝ)-1)) ≤
      1 / ((syl p m : ℝ) * ((syl p m : ℝ)-1)) := by
  have hs : Monotone (syl p) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [syl_step]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hm : (1 : ℝ) < syl p m := by
    exact_mod_cast (show 1 < syl p m from hp.trans (le_syl p m))
  have hmn' : (syl p m : ℝ) ≤ syl p n := by exact_mod_cast hs hmn
  apply one_div_le_one_div_of_le (mul_pos (one_pos.trans hm) (sub_pos.mpr hm))
  exact mul_le_mul hmn' (sub_le_sub_right hmn' _) (sub_nonneg.mpr hm.le)
    (one_pos.trans_le (hm.le.trans hmn')).le

theorem sorted_excess {p n : ℕ} (hp : 2 ≤ p) (d : ℕ → ℕ)
    (hd : ∀ i ≤ n, 0 < d i) (hm : ∀ i < n, d i ≤ d (i+1))
    (hne : ∀ m ≤ n+1, (∑ i ∈ range m, 1 / (d i : ℝ)) ≠ 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i ∈ range (n+1), 1 / (d i : ℝ)) :
    1 / ((syl p n : ℝ)*((syl p n : ℝ)-1)) ≤
       (∑ i ∈ range (n+1), 1 / (d i : ℝ)) - 1 / (p : ℝ) := by
  let S (j : ℕ) := ∑ i ∈ range j, 1 / (d i : ℝ)
  have hex : ∃ j, 1 / (p : ℝ) < S j := ⟨n+1, hgt⟩
  have hl : Nat.find hex ≤ n+1 := Nat.find_min' hex hgt
  have hh := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! h
    rw [show Nat.find hex = 0 from by omega] at hh
    have hbase : S 0 = 0 := by simp [S]
    rw [hbase] at hh
    exact not_lt_of_ge (by positivity : 0 ≤ 1 / (p : ℝ)) hh
  obtain ⟨m, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [he] at hh hl
  have hpre (j : ℕ) (hj : j ≤ m) : S j < 1 / (p : ℝ) := by
    have h' : ¬ 1 / (p : ℝ) < S j := Nat.find_min hex (by omega)
    exact lt_of_le_of_ne (le_of_not_gt h') (hne j (by omega))
  have hgap := sharp_excess (n := m) hp d (fun i hi => hd i (by omega))
    (fun i hi => hm i (by omega)) hpre hh
  have hsum : S (m+1) ≤ S (n+1) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => by positivity)
  exact (weight_mono hp (by omega : m ≤ n)).trans
    (hgap.trans (sub_le_sub_right hsum _))

theorem general_excess {p n : ℕ} (hp : 2 ≤ p)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i)
    (hno : ∀ s : Finset (Fin (n+1)), (∑ i ∈ s, 1 / (x i : ℝ)) ≠ 1 / (p : ℝ))
    (hgt : 1 / (p : ℝ) < ∑ i, 1 / (x i : ℝ)) :
    1 / ((syl p n : ℝ)*((syl p n : ℝ)-1)) ≤
      (∑ i, 1 / (x i : ℝ)) - 1 / (p : ℝ) := by
  let e := Tuple.sort x
  let d := fun i : ℕ => if h : i < n+1 then x (e ⟨i,h⟩) else 0
  have hsum : (∑ i ∈ range (n+1), 1 / (d i : ℝ)) = ∑ i, 1 / (x i : ℝ) := by
    rw [Finset.sum_range, ← Equiv.sum_comp e (fun j => 1 / (x j : ℝ))]
    exact sum_congr rfl fun i _ => by simp only [d, dif_pos i.isLt]
  rw [← hsum] at hgt ⊢
  refine sorted_excess hp d ?_ ?_ ?_ hgt
  · intro i hi
    rw [show d i = x (e ⟨i,by omega⟩) by simp only [d, dif_pos (by omega : i < n+1)]]
    exact lt_trans (by omega : 0 < p) (hx _)
  · intro i hi
    simp only [d, dif_pos (by omega : i < n+1), dif_pos (by omega : i+1 < n+1)]
    exact Tuple.monotone_sort x (Fin.mk_le_mk.mpr (Nat.le_succ i))
  · intro m hm
    let f := (Fin.castLEEmb hm).trans e.toEmbedding
    have h := hno (univ.map f)
    rw [sum_map] at h
    rw [Finset.sum_range]
    intro heq
    apply h
    refine Eq.trans ?_ heq
    refine sum_congr rfl fun i _ => ?_
    rw [show d i.val = x (f i) from by
      unfold d
      rw [dif_pos (i.isLt.trans_le hm)]
      rfl]

/-- Optimal terminal bound for n+1 integer variables, with no primality
or distinctness assumption. See sharp_fill for attainment. -/
theorem optimal_bound {p n R c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : c*p=R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x) :
    p*(R+p) ≤ syl p n*(syl p n-1) := by
  obtain ⟨hgt, hsmall⟩ := filling_excess hp ht x hx hf
  have hlt := (general_excess hp x hx (no_exact_subsum (by omega) x hx hf) hgt).trans_lt hsmall
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at ht; omega
  have hR : 0 < R := by have := Nat.le_mul_of_pos_left p hc; omega
  have hs : 1 ≤ syl p n := (by omega : 1 ≤ p).trans (le_syl p n)
  have hs' : (1 : ℝ) < syl p n := by
    exact_mod_cast (show 1 < syl p n from hp.trans (le_syl p n))
  have hnat : p*R < syl p n*(syl p n-1) := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one]
    exact (one_div_lt_one_div (mul_pos (one_pos.trans hs') (sub_pos.mpr hs'))
      (by positivity)).mp hlt
  obtain ⟨a, b, hab, he⟩ := sharp_port hp hn
  rw [← he] at hnat ⊢
  have hRb := Nat.lt_of_mul_lt_mul_left hnat
  have hca : c*p < (a+1)*p := by rw [ht, add_mul, hab, one_mul]; omega
  have hle : c ≤ a := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hca)
  have hle' := Nat.mul_le_mul_right p hle
  rw [ht, hab] at hle'
  exact Nat.mul_le_mul_left _ (by omega)

private theorem previous_weight {p m R : ℕ} (hp : 2 ≤ p)
    (he : p*(R+p) = syl p (m+1) * (syl p (m+1)-1)) :
    syl p m * (syl p m - 1) ≤ p*R := by
  have hm := le_syl p m
  have hd : syl p m + syl p m ≤ syl p (m+1) := by
    rw [syl_step, ← mul_two]
    exact Nat.mul_le_mul_left _ (by omega)
  have hh := Nat.mul_le_mul hd (show syl p m ≤ syl p (m+1)-1 by omega)
  rw [add_mul, ← he, mul_add p R] at hh
  have h1 := Nat.mul_le_mul hm hm
  have h2 := Nat.mul_le_mul_left (syl p m) (Nat.sub_le (syl p m) 1)
  omega

/-- At the maximum every proper subfamily lies below the threshold. -/
theorem prefix_below {p n R c : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : c*p=R+1)
    (x : Fin (n+1) → ℕ) (hx : ∀ i, p < x i) (hf : fill R c x)
    (he : p*(R+p) = syl p n*(syl p n-1))
    (s : Finset (Fin (n+1))) (hs : s ≠ univ) :
    (∑ i ∈ s, 1 / (x i : ℝ)) < 1 / (p : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    have hp₀ : 0 < p := by omega
    have hno := no_exact_subsum hp₀ x hx hf
    by_contra! hle
    have hgt := lt_of_le_of_ne hle (hno s).symm
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show s.card ≠ 0 by
      intro hz
      rw [card_eq_zero.mp hz, sum_empty] at hgt
      exact not_lt_of_ge (by positivity : 0 ≤ 1 / (p : ℝ)) hgt)
    have hcard := card_lt_card (ssubset_univ_iff.mpr hs)
    rw [card_fin, hm] at hcard
    let f := (s.orderEmbOfFin hm).toEmbedding
    have hfmap : univ.map f = s := map_orderEmbOfFin_univ s hm
    have hsum : (∑ i, 1 / (x (f i) : ℝ)) = ∑ j ∈ s, 1 / (x j : ℝ) := by
      rw [← hfmap, sum_map]
    have hno' (t : Finset (Fin (m+1))) : (∑ i ∈ t, 1 / (x (f i) : ℝ)) ≠ 1 / (p : ℝ) := by
      have h := hno (t.map f)
      rwa [sum_map] at h
    have hgap := general_excess hp (fun i => x (f i)) (fun i => hx _) hno'
      (by rwa [hsum])
    rw [hsum] at hgap
    have hsub : (∑ i ∈ s, 1 / (x i : ℝ)) ≤ ∑ i, 1 / (x i : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    have hlt := ((weight_mono hp (by omega : m ≤ n)).trans hgap).trans_lt
      ((sub_le_sub_right hsub _).trans_lt (filling_excess hp ht x hx hf).2)
    have hs' : (1 : ℝ) < syl p n := by
      exact_mod_cast (show 1 < syl p n from hp.trans (le_syl p n))
    have hprev : (syl p n : ℝ) * ((syl p n : ℝ)-1) ≤ (p : ℝ) * R := by
      have hh := (Nat.cast_le (α := ℝ)).mpr (previous_weight hp he)
      rwa [Nat.cast_mul, Nat.cast_sub (by have := le_syl p n; omega : 1 ≤ syl p n),
        Nat.cast_one, Nat.cast_mul] at hh
    exact not_lt_of_ge (one_div_le_one_div_of_le
      (mul_pos (one_pos.trans hs') (sub_pos.mpr hs')) hprev) hlt

end Splitting

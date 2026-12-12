import Splitting.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-! Two readings of "component" for equation (28). -/
namespace Splitting
noncomputable section
open Set Filter Topology
open scoped ContDiff

abbrev X := Fin 5 → ℝ
abbrev Y := Fin 4 → ℝ

def locus (R c a : ℝ) : Set X := {x | (∀ i, a < x i) ∧ fill R c x}

def base (R c : ℝ) : Set Y := {y | (∀ i, 0 < y i) ∧ R * (∑ i, y i) < c}

def height (R c : ℝ) (y : Y) : ℝ := (R + ∏ i, y i) / (c - R * ∑ i, y i)

def chart (R c : ℝ) (y : Y) : X :=
  Fin.cons (α := fun _ => ℝ) (height R c y) (fun i => (y i)⁻¹)

def project (x : X) : Y := fun i => (x i.succ)⁻¹

/-- The component is a smooth graph locally, in the original coordinates. -/
def SmoothGraph (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ f : Y → ℝ, ContDiffAt ℝ ∞ f (Fin.tail x) ∧
    ∀ᶠ u in 𝓝 (Fin.tail x), ∀ z : ℝ,
      Fin.cons (α := fun _ => ℝ) z u ∈ S ↔ z = f u

def AboveComponent (R c p : ℝ) : Prop :=
  ∃ x ∈ locus R c p, SmoothGraph (connectedComponentIn (locus R c p) x) ∧
    (∀ b : ℝ, ∃ y ∈ connectedComponentIn (locus R c p) x, ∃ i, b < y i)

variable {R c p : ℝ}

private lemma reciprocal {x : X} (hx : ∀ i, 0 < x i) :
    fill R c x ↔ c = (∏ i, (x i)⁻¹) + R * ∑ i, (x i)⁻¹ := by
  have hP : (∏ i, x i) ≠ 0 := (Finset.prod_pos fun i _ => hx i).ne'
  rw [← mul_left_inj' hP, add_mul, Finset.prod_inv_distrib, inv_mul_cancel₀ hP,
    mul_assoc, Finset.sum_mul]
  unfold fill
  have h (i : Fin 5) : (x i)⁻¹ * ∏ j, x j = ∏ j ∈ Finset.univ.erase i, x j := by
    rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i),
      inv_mul_cancel_left₀ (hx i).ne']
  simp_rw [h]

private lemma linear {x : X} (hx : ∀ i, 0 < x i) :
    fill R c x ↔ x 0 * (c - R * ∑ i, project x i) = R + ∏ i, project x i := by
  rw [reciprocal hx, Fin.prod_univ_succ, Fin.sum_univ_succ]
  unfold project
  have h := (hx 0).ne'
  rw [← mul_right_inj' h]
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [show x 0 * R * (x 0)⁻¹ = R by field_simp]
  constructor <;> intro e <;> linear_combination e

private lemma as_graph (hr : 0 < R) {x : X} (hx : ∀ i, 0 < x i) :
    fill R c x ↔ project x ∈ base R c ∧ x 0 = height R c (project x) := by
  have hy : ∀ i, 0 < project x i := fun i => inv_pos.mpr (hx i.succ)
  rw [linear hx]
  constructor
  · intro h
    have ht : 0 < R + ∏ i, project x i :=
      add_pos hr (Finset.prod_pos fun i _ => hy i)
    have hd : 0 < c - R * ∑ i, project x i :=
      pos_of_mul_pos_right (h.symm ▸ ht : 0 < x 0 * (c - R * ∑ i, project x i)) (hx 0).le
    exact ⟨⟨hy, sub_pos.mp hd⟩, (eq_div_iff hd.ne').mpr h⟩
  · rintro ⟨hy', he⟩
    exact (eq_div_iff (sub_pos.mpr hy'.2).ne').mp he

private lemma project_chart (y : Y) : project (chart R c y) = y := by
  ext i
  simp [project, chart]

private lemma chart_mem (hr : 0 < R) {y : Y} (hy : y ∈ base R c) :
    chart R c y ∈ locus R c 0 := by
  have hx : ∀ i, 0 < chart R c y i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [chart, Fin.cons_zero, height]
      exact div_pos (add_pos hr (Finset.prod_pos fun j _ => hy.1 j)) (sub_pos.mpr hy.2)
    · simpa [chart] using hy.1 j
  refine ⟨hx, (as_graph hr hx).mpr ?_⟩
  rw [project_chart]
  exact ⟨hy, Fin.cons_zero _ _⟩

private lemma height_smooth {y : Y} (hy : y ∈ base R c) :
    ContDiffAt ℝ ∞ (height R c) y := by
  unfold height
  have hd (j : Fin 4) : ContDiffAt ℝ ∞ (fun u : Y => u j) y :=
    contDiffAt_pi.mp (contDiffAt_id (x := y)) j
  apply ContDiffAt.div
  · simp only [Fin.prod_univ_four]
    exact contDiffAt_const.add ((((hd 0).mul (hd 1)).mul (hd 2)).mul (hd 3))
  · simp only [Fin.sum_univ_four]
    exact contDiffAt_const.sub (contDiffAt_const.mul
      ((((hd 0).add (hd 1)).add (hd 2)).add (hd 3)))
  · exact (sub_pos.mpr hy.2).ne'

private lemma chart_continuous : ContinuousOn (chart R c) (base R c) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  rw [continuousAt_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [chart, Fin.cons_zero]
    exact (height_smooth hy).continuousAt
  · simp only [chart, Fin.cons_succ]
    exact (continuous_apply j).continuousAt.inv₀ (hy.1 j).ne'

private lemma convex_base : Convex ℝ (base R c) := by
  intro y hy z hz a b ha hb hab
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst a
      simpa [show b = 1 by linarith] using hz.1 i
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hy.1 i)) (mul_nonneg hb (hz.1 i).le)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have h1 := hy.2
    have h2 := hz.2
    rcases ha.eq_or_lt with h | h
    · subst a
      simpa [show b = 1 by linarith] using h2
    · linarith only [mul_lt_mul_of_pos_left h1 h, mul_le_mul_of_nonneg_left h2.le hb,
        congrArg (· * c) hab]

theorem positive_preconnected (hr : 0 < R) : IsPreconnected (locus R c 0) := by
  have he : locus R c 0 = chart R c '' base R c := by
    ext x
    constructor
    · rintro ⟨hx, hf⟩
      obtain ⟨hy, eq⟩ := (as_graph hr hx).mp hf
      refine ⟨project x, hy, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [chart] using eq.symm
      · simp [chart, project]
    · rintro ⟨y, hy, rfl⟩
      exact chart_mem hr hy
  rw [he]
  exact convex_base.isPreconnected.image _ chart_continuous

private def inv4 (u : Y) : Y := fun i => (u i)⁻¹

private lemma inv_smooth {u : Y} (hu : ∀ i, 0 < u i) :
    ContDiffAt ℝ ∞ inv4 u := by
  apply contDiffAt_pi.mpr
  intro i
  exact (contDiffAt_pi.mp (contDiffAt_id (𝕜 := ℝ) (x := u)) i).inv (hu i).ne'

private lemma cons_inv {u : Y} {z : ℝ} :
    project (Fin.cons (α := fun _ => ℝ) z u) = inv4 u := by
  ext
  simp [project, inv4]

theorem component_smooth (hr : 0 < R) (hp : 0 ≤ p) (a : X) :
    SmoothGraph (connectedComponentIn (locus R c p) a) := by
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := connectedComponentIn_subset _ _ hx
  have hx₀ (i) := hp.trans_lt (hx₁ i)
  obtain ⟨hy, he⟩ := (as_graph hr hx₀).mp hx₂
  let v : Y := Fin.tail x
  let f : Y → ℝ := height R c ∘ inv4
  let g : Y → X := fun u => Fin.cons (α := fun _ => ℝ) (f u) u
  have hv : inv4 v ∈ base R c := hy
  have hv₀ (i : Fin 4) : 0 < v i := hx₀ i.succ
  have hfs : ContDiffAt ℝ ∞ f v := (height_smooth hv).comp v (inv_smooth hv₀)
  change x 0 = f v at he
  have hgv : g v = x := by
    unfold g
    rw [← he]
    exact Fin.cons_self_tail x
  refine ⟨f, hfs, ?_⟩
  have hd : ∀ᶠ u in 𝓝 v, R * (∑ i, inv4 u i) < c := by
    have hs : ContinuousAt (fun u : Y => R * ∑ i, inv4 u i) v := by
      have hi := continuousAt_pi.mp (inv_smooth hv₀).continuousAt
      simp only [Fin.sum_univ_four]
      exact continuousAt_const.mul ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3))
    exact hs.eventually_lt continuousAt_const hv.2
  have hl : ∀ᶠ u in 𝓝 v, ∀ i, p < u i :=
    eventually_all.mpr fun i =>
      continuousAt_const.eventually_lt (continuous_apply i).continuousAt (hx₁ i.succ)
  have hz : ∀ᶠ u in 𝓝 v, p < f u :=
    continuousAt_const.eventually_lt hfs.continuousAt (he ▸ hx₁ 0)
  obtain ⟨r, hr', hb⟩ := Metric.mem_nhds_iff.mp (hd.and (hl.and hz))
  have good {u} (hu : u ∈ Metric.ball v r) : inv4 u ∈ base R c := by
    exact ⟨fun i => inv_pos.mpr (hp.trans_lt ((hb hu).2.1 i)), (hb hu).1⟩
  have hcont : ContinuousOn g (Metric.ball v r) := by
    have eq : g = chart R c ∘ inv4 := by
      funext u
      simp [g, chart, f, inv4, Function.comp_def]
    rw [eq]
    exact chart_continuous.comp (fun u hu =>
      (inv_smooth fun i => hp.trans_lt ((hb hu).2.1 i)).continuousAt.continuousWithinAt)
      (fun _ => good)
  have hs : g '' Metric.ball v r ⊆ locus R c p := by
    rintro _ ⟨u, hu, rfl⟩
    have hu₁ : ∀ i, p < g u i := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [g] using (hb hu).2.2
      · simpa [g] using (hb hu).2.1 j
    refine ⟨hu₁, (as_graph hr fun i => hp.trans_lt (hu₁ i)).mpr ?_⟩
    simp only [g, cons_inv, Fin.cons_zero]
    exact ⟨good hu, rfl⟩
  have hsub : g '' Metric.ball v r ⊆ connectedComponentIn (locus R c p) x :=
    ((convex_ball v r).isPreconnected.image _ hcont).subset_connectedComponentIn
      ⟨v, Metric.mem_ball_self hr', hgv⟩ hs
  rw [← connectedComponentIn_eq hx] at hsub
  filter_upwards [Metric.ball_mem_nhds v hr'] with u hu z
  constructor
  · intro h
    obtain ⟨hz₁, hz₂⟩ := connectedComponentIn_subset _ _ h
    have h' := ((as_graph hr fun i => hp.trans_lt (hz₁ i)).mp hz₂).2
    simpa only [cons_inv, Fin.cons_zero] using h'
  · intro h
    subst z
    exact hsub ⟨u, hu, rfl⟩

/-- On the full positive hypersurface the component always meets x₁ = p. -/
theorem full_component_hits_wall (hr : 0 < R) (hp : 0 < p) (ht : c*p = R+1)
    {x : X} (hx : x ∈ locus R c 0) :
    ∃ z ∈ connectedComponentIn (locus R c 0) x, z 1 = p := by
  rw [(positive_preconnected hr).connectedComponentIn hx]
  let y : Y := ![1/p, 1/(4*p*R), 1/(4*p*R), 1/(4*p*R)]
  have hy : y ∈ base R c := by
    constructor
    · intro i
      fin_cases i <;> simp [y] <;> positivity
    · have h : (R * ∑ i, y i) * p = R + 3/4 := by
        simp [y, Fin.sum_univ_four]
        field_simp
        ring
      exact lt_of_mul_lt_mul_right (by linarith : (R * ∑ i, y i) * p < c * p) hp.le
  refine ⟨chart R c y, chart_mem hr hy, ?_⟩
  change chart R c y (0 : Fin 4).succ = _
  simp [chart, y]

private def diag (R c t : ℝ) : Y := fun _ => (c - 1/t)/(4*R)

private lemma on_ray (hr : 1 ≤ R) (hp : 0 < p) (ht : c*p = R+1)
    {t : ℝ} (h : p < t) :
    diag R c t ∈ base R c ∧ t < chart R c (diag R c t) 0 ∧
      chart R c (diag R c t) ∈ locus R c p := by
  have hr' : 0 < R := by linarith
  have ht' := hp.trans h
  have hc : 0 < c := pos_of_mul_pos_left (by linarith : 0 < c*p) hp.le
  have hct : 1/t < c := (div_lt_iff₀ ht').mpr (by nlinarith)
  have hy (i) : 0 < diag R c t i :=
    div_pos (sub_pos.mpr hct) (by positivity)
  have hd : c - R * ∑ i, diag R c t i = 1/t := by
    simp only [Fin.sum_univ_four, diag]
    field_simp
    ring
  have hb : diag R c t ∈ base R c :=
    ⟨hy, sub_pos.mp (hd.symm ▸ (show 0 < 1/t by positivity))⟩
  have hb' : t < chart R c (diag R c t) 0 := by
    simp only [chart, Fin.cons_zero, height, hd]
    rw [lt_div_iff₀ (by positivity : 0 < 1/t), mul_one_div, div_self ht'.ne']
    exact hr.trans_lt (lt_add_of_pos_right _ (Finset.prod_pos fun i _ => hy i))
  refine ⟨hb, hb', ?_, (chart_mem hr' hb).2⟩
  intro i
  refine Fin.cases (h.trans hb') (fun j => ?_) i
  simp only [chart, Fin.cons_succ]
  rw [lt_inv_comm₀ hp (hy j), ← one_div]
  unfold diag
  rw [div_lt_div_iff₀ (by positivity) hp]
  nlinarith [div_pos hp ht', show 0 < 1/t by positivity,
    mul_pos hp (show 0 < 1/t by positivity)]

theorem real_five (hr : 1 ≤ R) (hp : 0 < p) (ht : c*p = R+1) :
    AboveComponent R c p := by
  let γ : ℝ → X := chart R c ∘ diag R c
  have hcont : ContinuousOn γ (Ioi p) := by
    apply chart_continuous.comp _ (fun _ h => (on_ray hr hp ht h).1)
    intro t h
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    have ht' : 0 < t := hp.trans h
    unfold diag
    fun_prop (disch := positivity)
  let a := γ (p+1)
  have hmem : a ∈ γ '' Ioi p := ⟨p+1, show p < p+1 by linarith, rfl⟩
  have sub : γ '' Ioi p ⊆ locus R c p := by
    rintro _ ⟨t,h,rfl⟩
    exact (on_ray hr hp ht h).2.2
  refine ⟨a, sub hmem, component_smooth (by linarith) hp.le a, ?_⟩
  intro b
  obtain ⟨t, hmax⟩ := exists_gt (max p b)
  obtain ⟨h,h'⟩ := max_lt_iff.mp hmax
  refine ⟨γ t, (isPreconnected_Ioi.image γ hcont).subset_connectedComponentIn hmem sub
    ⟨t, h, rfl⟩, 0, h'.trans (on_ray hr hp ht h).2.1⟩

end
end Splitting

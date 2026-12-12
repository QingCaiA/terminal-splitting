import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The polynomial equation in Wang (2026), §19, written without subtraction. -/

noncomputable section
namespace Splitting

def fill {ι A : Type} [Fintype ι] [DecidableEq ι] [CommSemiring A] (R c : A) (x : ι → A) : Prop :=
  c * (∏ i, x i) = 1 + R * (∑ i, ∏ j ∈ Finset.univ.erase i, x j)

end Splitting

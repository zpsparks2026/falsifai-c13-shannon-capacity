import Spec
import CheckedTable

namespace OddCycle

open ShannonBounds
open scoped BigOperators

/-- A family in a cycle power together with its explicitly tabulated sizes. -/
structure Block {A : Type} [Fintype A] (n : ℕ) (sep : A → A → Bool)
    (d : ℕ) (weight : A → ℕ) where
  family : Realisation A sep (Power n d)
  sizes : ∀ a, family.w a = weight a

namespace Block

variable {A : Type} [Fintype A] [DecidableEq A] {n q : ℕ} {sep : A → A → Bool}

/-- Apply a substitution to children whose dimensions and weight tables may differ. -/
def join (lengths : Fin q → ℕ) (weights : Fin q → A → ℕ)
    (kids : (i : Fin q) → Block n sep (lengths i) (weights i))
    (entries : List (A × CheckedTable.Row A q))
    (ok : CheckedTable.sparseOK sep entries = true)
    (out : A → ℕ)
    (count : ∀ a, CheckedTable.rowWeight (CheckedTable.lookupRow entries a) weights = out a) :
    Block n sep (∑ i, lengths i) out where
  family := Realisation.multiSubst lengths (fun i => (kids i).family)
    (CheckedTable.mkSparseSubst sep entries ok)
  sizes := by
    intro a
    rw [w_multiSubst]
    simp only [Block.sizes]
    exact (CheckedTable.sum_mkSparseSubst sep entries ok a weights).trans (count a)

/-- The count of the terminal row is attained as a lower bound on the independence number. -/
theorem finish (lengths : Fin q → ℕ) (weights : Fin q → A → ℕ)
    (kids : (i : Fin q) → Block n sep (lengths i) (weights i))
    (row : CheckedTable.Row A q) (ok : CheckedTable.rowOK sep row = true)
    (m : ℕ) (count : CheckedTable.rowWeight row weights = m) :
    m ≤ alpha n (∑ i, lengths i) := by
  have bound := le_indepNum_multiCode lengths (fun i => (kids i).family)
    (CheckedTable.mkCode sep row ok)
  simp only [Block.sizes] at bound
  rwa [CheckedTable.sum_mkCode sep row ok weights, count] at bound

end Block
end OddCycle

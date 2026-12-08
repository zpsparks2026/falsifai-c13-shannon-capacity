import ShannonBounds.Defs
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Odd cycles and their strong powers

The graph and independence number use Mathlib's finite simple graphs.
Strong powers and the real supremum follow Buys, Polak and Zuiddam.
-/

namespace OddCycle

abbrev Power (n d : ℕ) : SimpleGraph (Fin d → Fin n) :=
  SimpleGraph.strongPower (SimpleGraph.cycleGraph n) d

noncomputable abbrev alpha (n d : ℕ) : ℕ := (Power n d).indepNum

noncomputable abbrev theta (n : ℕ) : ℝ :=
  ShannonBounds.shannonCapacity (SimpleGraph.cycleGraph n)

/-- Subtraction in `Fin n` computes the nonnegative residue of the difference. -/
theorem residue_formula {n : ℕ} (a b : Fin n) :
    (a - b).val = ((n - b.val) + a.val) % n := Fin.val_sub _ _

theorem far_iff {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ¬ (a = b ∨ (SimpleGraph.cycleGraph n).Adj a b) ↔
      2 ≤ (a - b).val ∧ (a - b).val ≤ n - 2 := by
  rw [SimpleGraph.cycleGraph_adj', Fin.ext_iff]
  rcases lt_trichotomy a.val b.val with h | h | h
  · rw [(Fin.coe_sub_iff_lt).2 (show a < b from h),
        Fin.sub_val_of_le (show a ≤ b from h.le)]
    have := b.isLt
    omega
  · have e : a = b := Fin.ext h
    subst b
    simp [Fin.sub_val_of_le]
  · rw [Fin.sub_val_of_le (show b ≤ a from h.le),
        (Fin.coe_sub_iff_lt).2 (show b < a from h)]
    have := a.isLt
    omega

/-- Distinct words are nonadjacent exactly when one coordinate separates them. -/
theorem nonadjacent_iff {n d : ℕ} (hn : 3 ≤ n)
    {x y : Fin d → Fin n} (hxy : x ≠ y) :
    ¬ (Power n d).Adj x y ↔
      ∃ i, 2 ≤ (x i - y i).val ∧ (x i - y i).val ≤ n - 2 := by
  change ¬ (x ≠ y ∧ ∀ i, x i = y i ∨ (SimpleGraph.cycleGraph n).Adj (x i) (y i)) ↔ _
  classical
  constructor
  · intro h
    by_contra! hall
    apply h
    refine ⟨hxy, fun i => ?_⟩
    by_contra hc
    exact (by have := (far_iff hn (x i) (y i)).1 hc; have := hall i this.1; omega : False)
  · rintro ⟨i, hi⟩ h
    exact (far_iff hn (x i) (y i)).2 hi (h.2 i)

theorem capacity_of_card {n d m : ℕ} (hd : 0 < d) (hm : m ≤ alpha n d) :
    (m : ℝ) ^ (1 / (d : ℝ)) ≤ theta n := by
  have hc : (m : ℝ) ≤ (alpha n d : ℝ) := by exact_mod_cast hm
  exact (Real.rpow_le_rpow (by positivity) hc (by positivity : 0 ≤ 1 / (d : ℝ))).trans
    (ShannonBounds.shannonCapacity_ge_root _ d hd)

end OddCycle

/-
C13 K021 capacity bound.  Generated certificate by Claude (falsIF.ai); framework from
Buys-Polak-Zuiddam and Hall (Apache-2.0).
-/
import C13.Final

namespace C13Cert

open ShannonBounds OddCycle

/-- Strict 15-digit truncation of `M ^ (1/522)`. -/
def num : ℕ := 6302931380183241
def den : ℕ := 1000000000000000

/-- Buys-Polak-Zuiddam's Lean-certified C13 bound, `6.302926729310108`. -/
def bpzNum : ℕ := 6302926729310108

theorem integer_lower : num ^ 522 ≤ M * den ^ 522 := by decide +kernel

/-- The truncation is tight: the next 15-digit decimal exceeds the exact root. -/
theorem integer_tight : M * den ^ 522 < (num + 1) ^ 522 := by decide +kernel

theorem root_bound : (M : ℝ) ^ (1 / (522 : ℝ)) ≤ theta 13 :=
  capacity_of_card (by decide : 0 < 522) independence

theorem lower_le_root : (num : ℝ) / den ≤ (M : ℝ) ^ (1 / (522 : ℝ)) := by
  have hb : (0 : ℝ) < den := by norm_num [den]
  have hk : (0 : ℝ) < (522 : ℕ) := by norm_num
  have h := integer_lower
  have h' : ((num : ℝ) / den) ^ (522 : ℕ) ≤ (M : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hb _)]
    exact_mod_cast h
  have hnn : (0 : ℝ) ≤ (num : ℝ) / den := by positivity
  calc (num : ℝ) / den = (((num : ℝ) / den) ^ (522 : ℕ)) ^ (1 / (522 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
        norm_num
    _ ≤ (M : ℝ) ^ (1 / (522 : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-- **Θ(C13) ≥ 6.302931380183241.** -/
theorem c13LowerBound :
    (6.302931380183241 : ℝ) ≤ shannonCapacity (SimpleGraph.cycleGraph 13) := by
  have h := lower_le_root.trans root_bound
  have e : (6.302931380183241 : ℝ) = (num : ℝ) / den := by norm_num [num, den]
  rw [e]
  exact h

/-- The new bound strictly exceeds the Buys-Polak-Zuiddam Lean-certified bound. -/
theorem exceeds_bpz : bpzNum < num := by decide

end C13Cert

#print axioms C13Cert.independence
#print axioms C13Cert.c13LowerBound

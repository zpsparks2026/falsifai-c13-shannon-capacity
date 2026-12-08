/- K021 exact 30-decimal arithmetic extension.
   Author-directed falsIF.ai work, assisted by GPT-6.2.
   This module proves only arithmetic; the separate physical proof must
   establish the cardinality of the actual independent set. Apache-2.0. -/
import Mathlib

namespace C13ReleaseArithmetic
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 50000

def mass : Nat := 2297345100117223362457660148278964016676759124530392129264919020640277033826791401618812472723330824456213194560476980666800695207215470642379750645955455506015561540693212429224462510083535920080189450862760344411391831002470747769291624531493489404339680659373090904150517142915007584423486865484246991232075324297468312617519708279314037406047153867416056073995423260746910293494303592724913538486754918424135155712
def q : Nat := 6302931380183241298659005906785
def den : Nat := 10 ^ 30
def innerNum : Nat := 63029313801832412986590059067851
def innerDen : Nat := 10 ^ 31

/-- Exact enclosure of the construction's rate, not of the unknown capacity. -/
theorem rootBracket30 :
    q ^ 522 < mass * den ^ 522 ∧
      mass * den ^ 522 < (q + 1) ^ 522 := by
  constructor <;> decide +kernel

theorem innerBracket31 : innerNum ^ 522 ≤ mass * innerDen ^ 522 := by
  decide +kernel

theorem innerLower :
    (innerNum : ℝ) / innerDen ≤ (mass : ℝ) ^ (1 / (522 : ℝ)) := by
  have hb : (0 : ℝ) < innerDen := by norm_num [innerDen]
  have h' : ((innerNum : ℝ) / innerDen) ^ (522 : ℕ) ≤ (mass : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hb _)]
    exact_mod_cast innerBracket31
  have hnn : (0 : ℝ) ≤ (innerNum : ℝ) / innerDen := by positivity
  calc
    (innerNum : ℝ) / innerDen =
        (((innerNum : ℝ) / innerDen) ^ (522 : ℕ)) ^ (1 / (522 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
          norm_num
    _ ≤ (mass : ℝ) ^ (1 / (522 : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-- Strict endpoint, conditional only on the independent-set root bridge. -/
theorem strictFromRoot (capacity : ℝ)
    (h : (mass : ℝ) ^ (1 / (522 : ℝ)) ≤ capacity) :
    (6.302931380183241298659005906785 : ℝ) < capacity := by
  exact lt_of_lt_of_le (by norm_num [innerNum, innerDen]) (innerLower.trans h)

#print axioms rootBracket30
#print axioms innerBracket31
#print axioms innerLower
#print axioms strictFromRoot
end C13ReleaseArithmetic

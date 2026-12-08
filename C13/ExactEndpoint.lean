/- Exact strict K021 release theorem. This does not change the candidate or
   the Claude-generated Main.lean. It is accepted only after actual
   kernel verification of Main and ExactArithmetic. -/
import C13.Main
import C13.ExactArithmetic

namespace C13Cert
open ShannonBounds OddCycle

theorem releaseMassMatch : C13ReleaseArithmetic.mass = M := by rfl

theorem strictLowerBound30 :
    (6.302931380183241298659005906785 : ℝ) <
      shannonCapacity (SimpleGraph.cycleGraph 13) := by
  apply C13ReleaseArithmetic.strictFromRoot
  rw [releaseMassMatch]
  exact root_bound

#print axioms releaseMassMatch
#print axioms strictLowerBound30
end C13Cert

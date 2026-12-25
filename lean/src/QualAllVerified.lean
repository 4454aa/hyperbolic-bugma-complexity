import QualBatch0
import QualBatch1
import QualBatch2
import QualBatch3
import QualBatch4
import QualBatch5
import QualBatch6
import QualBatch7
import QualBatch8
import QualBatch9
import QualBatch10
import QualBatch11
import QualBatch12
import QualTimerCore
namespace HyperbolicBugma.GlobalTransport
theorem qualAllVerified : QualAll := by
  intro gi hi
  have H:gi=0∨gi=1∨gi=2∨gi=3∨gi=4∨gi=5∨gi=6∨gi=7∨gi=8∨gi=9∨gi=10∨gi=11∨gi=12:=by omega
  rcases H with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact qualGroup0
  · exact qualGroup1
  · exact qualGroup2
  · exact qualGroup3
  · exact qualGroup4
  · exact qualGroup5
  · exact qualGroup6
  · exact qualGroup7
  · exact qualGroup8
  · exact qualGroup9
  · exact qualGroup10
  · exact qualGroup11
  · exact qualGroup12
open HyperbolicBugma.Game HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
theorem actual_timer_exponential_unconditional {n:Nat} (hn:3≤n) :
    (timerInitialGeometry n).rows.size=18171*n-12160 ∧
    ∃ s,initialTimerState n=some s ∧
      (∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤23788*2^n) ∧
      (∀ t k,t.status=1→Segments.Path (actualAction (timerInitialGeometry n)) s t k→2^n≤2*k) :=
  actual_timer_exponential_qual hn qualAllVerified
end HyperbolicBugma.GlobalTransport

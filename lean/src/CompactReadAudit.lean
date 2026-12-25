import ReadAudit
import InputSemantics
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LockCheck

def compactR (p : Nat) : Bool := p<257 && p !=231 && p !=232
def compactCut (s : State) := (cutIndex s).isSome
def compactGeometry : Geometry := geometry ((parseSweeps sweepText).getD #[])

def compactRead (r : Seed) (rev : Bool) : Bool :=
  let g:=compactGeometry
  match if rev then reverseSeed g r else some r.state with
  | none=>false
  | some root=>auditReads compactR g root rev compactCut

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem compact_first_read : compactRead seeds[0]! false=true := by native_decide

end HyperbolicBugma.ReadAudit

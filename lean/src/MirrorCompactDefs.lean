import MirrorAudit
import CompactDirectionalDefs
namespace HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.FastAudit HyperbolicBugma.MirrorPorts

def mirroredCompactGeometry : Geometry := mirrorGeometry compactGeometry

def compactTwinRoot (r : Seed) (rev : Bool) : Option State :=
  if rev then reverseSeed compactGeometry r else some r.state

def compactTwinCheck (r : Seed) (rev : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some root=>mirrorAudit compactGeometry root rev compactCut

theorem compactCut_mirror : CutInvariant compactCut := by
  intro s
  rfl

set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem mirrored_compact_geometry : checkGeometry mirroredCompactGeometry.rows=true := by native_decide

/-- Re-use the source coordinate guard after swapping local east/west.
    The physical coordinate embedding is supplied separately via the
    positive ordered chart. -/
def mirroredD (D : Nat→Nat→Bool) (p d : Nat) : Bool := D p (mirrorAction d)
def mirroredSweepQ (Q : Nat→Nat→Nat→Nat→Bool) (p port h k : Nat) : Bool :=
  Q p (mirrorAction port) (mirrorAction h) k

def compactTwinReads (D : Nat→Nat→Bool) (Q : Nat→Nat→Nat→Nat→Bool) (r : Seed) (rev : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some root=>auditReadsD (mirroredD D) (mirroredSweepQ Q) compactR
      mirroredCompactGeometry (mirrorState root) rev compactCut

end HyperbolicBugma.MirrorTemplate

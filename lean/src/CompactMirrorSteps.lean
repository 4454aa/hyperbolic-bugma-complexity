import CompactBackStandalone
import MirrorCompactDefs
import MirrorRotationAlgebra
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LocalGeometry HyperbolicBugma.MirrorPorts HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.ReadAudit HyperbolicBugma.GlobalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] lockRows compactGeometry mirroredCompactGeometry

def compactMirrorStepCheck : Bool :=
  (List.range compactFrames.size).all (fun p=>
    (List.range 4).all (fun d=>
      step mirroredCompactGeometry p (mirrorAction d)==
        (step compactGeometry p d).map (fun (q,h)=>(q,mirrorHeading h))))

theorem compact_mirror_steps_verified : compactMirrorStepCheck=true := by native_decide

theorem compact_mirror_step {p d : Nat} (hp : p<compactFrames.size) (hd : d<4) :
    step mirroredCompactGeometry p (mirrorAction d)=
      (step compactGeometry p d).map (fun (q,h)=>(q,mirrorHeading h)) :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp compact_mirror_steps_verified p (List.mem_range.mpr hp)) d (List.mem_range.mpr hd))

def normalCompactGeometry (rev : Bool) : Geometry := if rev then mirroredCompactGeometry else compactGeometry

theorem compact_normal_step (rev : Bool) {p d : Nat} (hp : p<compactFrames.size) (hd : d<4) :
    step (normalCompactGeometry rev) p (normalizedHeading rev d)=
      (step compactGeometry p d).map (fun (q,h)=>(q,normalizedHeading rev h)) := by
  cases rev
  · simp [normalCompactGeometry,normalizedHeading]
  · simpa [normalCompactGeometry,normalizedHeading,mirrorHeading_valid hd] using compact_mirror_step hp hd

end HyperbolicBugma.GlobalTransport

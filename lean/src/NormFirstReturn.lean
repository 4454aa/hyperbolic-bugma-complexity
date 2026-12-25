import WallNormRun
namespace HyperbolicBugma.WallPortNorm
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn
theorem outgoing_norm (g : Geometry) (root : State) (rev : Bool) :
    outgoing (normGeometry g) root rev=outgoing g root rev := by
  funext v
  rw [outgoing_eq,outgoing_eq,collect_norm]
end HyperbolicBugma.WallPortNorm

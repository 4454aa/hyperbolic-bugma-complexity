import CarrierOverlay
import CrossingTransport

namespace HyperbolicBugma.CrossRootOverlay
open HyperbolicBugma.Game HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CarrierOverlay HyperbolicBugma.RegionalSnapshot HyperbolicBugma.WriteFrame
open HyperbolicBugma.CellList

/-- The actual original crossing initializer is the zero-inventory
case of the regional carrier overlay. -/
theorem crossing_mkState_exact {g : Geometry} {p h a ah e eh v vh : Nat}
    (hA : step g p h=some (a,ah)) (hE : poseFor g sentinel=some (e,eh))
    (hV : step g e eh=some (v,vh)) :
    mkState g p h=some (buildRoot g.rows.size p h a ah e eh v vh []) := by
  simp [mkState,hA,hE,hV,buildRoot,install]

theorem crossing_root_payload {g : Geometry} {p h a ah e eh v vh q : Nat} {s : State}
    (hA : step g p h=some (a,ah)) (hE : poseFor g sentinel=some (e,eh))
    (hV : step g e eh=some (v,vh)) (hs : mkState g p h=some s)
    (hq : q<g.rows.size) (he : e≠q) (hv : v≠q) :
    mapEntity (fun _=>0) q s.cells[q]! = carrierPayload [] p h a ah q := by
  have hEq:=Option.some.inj (hs.symm.trans (crossing_mkState_exact hA hE hV))
  subst s
  exact buildRoot_payload [] hq he hv

end HyperbolicBugma.CrossRootOverlay

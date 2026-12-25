import GenericRootOverlay
import LongLockCore

namespace HyperbolicBugma.LongRootFiniteOverlay
open HyperbolicBugma.Game HyperbolicBugma.LongLock
open HyperbolicBugma.CrossingTransport (poseFor sentinel)
open HyperbolicBugma.CarrierOverlay HyperbolicBugma.RegionalSnapshot HyperbolicBugma.WriteFrame
open HyperbolicBugma.CellList
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] longGeometry longRows cutPoses inventory cleanInventory

/-- Restricted to the independently enumerated complete stock inventory,
the original initialization agrees with the explicitly normalized
carrier overlay. This checks only finite root-board equality; it does
not re-enumerate any game trajectories. -/
def rootEqCheck : Bool :=
  inventory.all (fun r=>(List.range 4).all fun i=>[false,true].all fun rev=>
    decide (rootState r i rev=GenericRootOverlay.root longGeometry longRows.size cutPoses[i]! r.entities rev))

theorem root_eq_verified : rootEqCheck=true := by native_decide

theorem root_generic_valid {r : Stock} {i : Nat} {rev : Bool} (hr:r∈inventory) (hi:i<4) :
    rootState r i rev=GenericRootOverlay.root longGeometry longRows.size cutPoses[i]! r.entities rev := by
  have h1:=List.all_eq_true.mp root_eq_verified r hr
  have h2:=List.all_eq_true.mp h1 i (List.mem_range.mpr hi)
  have hm:rev∈[false,true] := by cases rev <;> simp
  exact of_decide_eq_true (List.all_eq_true.mp h2 rev hm)

theorem root_data_valid {r : Stock} {i : Nat} {rev : Bool} {s : State}
    (hr:r∈inventory) (hi:i<4) (hs:rootState r i rev=some s) :
    ∃ p h0 a ah e eh v vh,cutPoses[i]! = (p,h0) ∧
      step longGeometry p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      poseFor longGeometry sentinel=some (e,eh) ∧
      step longGeometry e eh=some (v,vh) ∧
      s=buildRoot longRows.size p ((h0+if rev then 2 else 0)%4) a ah e eh v vh r.entities :=
  GenericRootOverlay.root_data ((root_generic_valid hr hi).symm.trans hs)

end HyperbolicBugma.LongRootFiniteOverlay

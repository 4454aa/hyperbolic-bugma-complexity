import OuterGeometryCompute
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
set_option maxHeartbeats 1000000

/-- Exact membership accelerator, independent of the geometric rule.
No collision can change the result because HashMap.get? is equality-based. -/
def parkIndex (park : List Vec) : Index := indexOf park.toArray

theorem parkIndex_eq (park : List Vec) (x : Vec) : ((parkIndex park).get? x).isSome = park.contains x := by
  have h : ((parkIndex park).get? x).isSome=true ↔ park.contains x=true := by
    unfold parkIndex
    rw [List.contains_iff_mem]
    simpa only [List.toList_toArray] using (index_present (xs:=park.toArray) (x:=x))
  cases ha:((parkIndex park).get? x).isSome <;> cases hb:park.contains x <;> simp_all

def hashedWorldFree (park : List Vec) (x : Vec) : Bool :=
  !((parkIndex park).get? x).isSome && x != goalCells[0]! && x != goalCells[1]!

theorem hashedWorldFree_eq (park : List Vec) : hashedWorldFree park=computeWorldFree park := by
  funext x
  unfold hashedWorldFree computeWorldFree
  rw [parkIndex_eq]

end HyperbolicBugma.GlobalTransport

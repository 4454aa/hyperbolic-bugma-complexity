import SharedRootAudit
import LongCombinedSetup
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.GuardGeometry HyperbolicBugma.FirstReturn
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def longBatch (i : Nat) : List Stock := (inventory.drop (i*4)).take 4

def longRootCases (rs : List Stock) : List RootCase :=
  rs.flatMap (fun r=>(List.range 4).flatMap (fun i=>
    [false,true].filterMap (fun rev=>(rootState r i rev).map (fun s=>(s,rev)))))

theorem longRootCases_mem {r : Stock} {rs : List Stock} {s : State} {rev : Bool} {i : Nat}
    (hr : r∈rs) (hi : i<4) (hs : rootState r i rev=some s) :
    (s,rev)∈longRootCases rs := by
  apply List.mem_flatMap.mpr
  refine ⟨r,hr,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  cases rev <;> simp [hs]

theorem longBatch_cover_checked : inventory.all (fun r=>(List.range 4).any (fun i=>(longBatch i).contains r))=true := by native_decide
theorem longBatch_cover {r : Stock} (hr : r∈inventory) : ∃ i,i<4 ∧ r∈longBatch i := by
  obtain ⟨i,hi,h⟩:=List.any_eq_true.mp (List.all_eq_true.mp longBatch_cover_checked r hr)
  exact ⟨i,List.mem_range.mp hi,List.contains_iff_mem.mp h⟩

def longSharedBatchAudit (i : Nat) : Bool :=
  sharedAudit allLocalDirections longLocalSweeps lockR19 longGeometry LongLock.isCut (longRootCases (longBatch i))

theorem longSharedBatch_certified {b i : Nat} {r : Stock} {s : State} {rev : Bool}
    (ha : longSharedBatchAudit b=true) (hr : r∈longBatch b) (hi : i<4) (hs : rootState r i rev=some s) :
    CertifiedActions allLocalDirections longLocalSweeps lockR19 longGeometry s rev LongLock.isCut :=
  shared_certified ha (longRootCases_mem hr hi hs)

def crossRootCases : List RootCase :=
  (List.range 4).flatMap (fun i=>[false,true].filterMap (fun rev=>(initial i rev).map (fun s=>(s,rev))))
theorem crossRootCases_mem {i : Nat} {rev : Bool} {s : State}
    (hi : i<4) (hs : initial i rev=some s) : (s,rev)∈crossRootCases := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  cases rev <;> simp [hs]
def crossSharedAudit : Bool :=
  sharedAudit allLocalDirections crossLocalSweeps crossR19 CrossingTransport.crossingGeometry CrossingTheorems.isCut crossRootCases
theorem crossShared_certified {i : Nat} {rev : Bool} {s : State}
    (ha : crossSharedAudit=true) (hi : i<4) (hs : initial i rev=some s) :
    CertifiedActions allLocalDirections crossLocalSweeps crossR19 CrossingTransport.crossingGeometry s rev CrossingTheorems.isCut :=
  shared_certified ha (crossRootCases_mem hi hs)
end HyperbolicBugma.ReadAudit

import CanonicalPrepareMap
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem prepared_rows_size (fs:Array Frame) :
    (fullG (preparedArray fs)).rows.size=(fullG fs).rows.size := by
  simp only [full_rows,atlas_row_size,prepared_size]

theorem centers_array (fs:Array Frame) :
    (centerVector fs).toArray=fs.map Frame.c0 := by
  unfold centerVector
  rw [Vector.toArray_map]
  rfl

/-- Equal center arrays give the same legality predicate regardless of the
    proof witnessing their vector sizes. -/
theorem legal_of_array_eq {n m:Nat} {cs:Vector Vec n} {ds:Vector Vec m}
    (h:ds.toArray=cs.toArray) (hv:legalCenters cs) : legalCenters ds := by
  have hn:m=n:=ds.size_toArray.symm.trans ((congrArg Array.size h).trans cs.size_toArray)
  subst m
  have he:ds=cs:=Vector.toArray_inj.mp h
  rwa [he]

theorem prepare_at {n:Nat} (cs:Vector Vec n) (i:Nat) (hi:i<n) :
    (prepare cs)[i]=(canonicalResolve decimalKey cs[i]).getD origin := by
  unfold prepare
  exact Vector.getElem_ofFn hi

theorem prepare_eq_map {n:Nat} (cs:Vector Vec n) :
    prepare cs=cs.map (fun c=>(canonicalResolve decimalKey c).getD origin) := by
  apply Vector.ext
  intro i hi
  rw [prepare_at _ _ hi,Vector.getElem_map]

theorem prepare_array {n:Nat} (cs:Vector Vec n) :
    (prepare cs).toArray=cs.toArray.map (fun c=>(canonicalResolve decimalKey c).getD origin) := by
  rw [prepare_eq_map,Vector.toArray_map]

theorem prepare_congr_array {n m:Nat} {cs:Vector Vec n} {ds:Vector Vec m}
    (h:cs.toArray=ds.toArray) :
    (prepare cs).toArray=(prepare ds).toArray := by
  rw [prepare_array,prepare_array,h]

attribute [local irreducible] fullG fromFrames preparedArray centerVector framesVector prepare

theorem prepared_centers_array (fs:Array Frame) (hv:legalCenters (centerVector fs)) :
    (centerVector (preparedArray fs)).toArray=(centerVector fs).toArray := by
  rw [centers_array,centers_array,prepared_map_eq fs hv]

theorem prepared_centers_legal (fs:Array Frame) (hv:legalCenters (centerVector fs)) :
    legalCenters (centerVector (preparedArray fs)) :=
  legal_of_array_eq (prepared_centers_array fs hv) hv

theorem centers_nat (fs:Array Frame) (i:Nat) (hi:i<(fullG fs).rows.size) :
    (centerVector fs)[i]=fs[i]!.c0 :=
  centers_entry fs ⟨i,hi⟩

theorem prepare_idempotent (fs:Array Frame) (hv:legalCenters (centerVector fs)) :
    prepare (centerVector (preparedArray fs))=framesVector (preparedArray fs) := by
  apply Vector.toArray_inj.mp
  have H:=prepare_congr_array (prepared_centers_array fs hv)
  rw [H]
  unfold framesVector preparedArray
  rfl

end HyperbolicBugma.CanonicalGaugeGeometry

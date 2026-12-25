import CanonicalGaugeGeometry
import InputResolve
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def centerVector (fs:Array Frame) : Vector Vec (fullG fs).rows.size :=
  (framesVector fs).map Frame.c0

def preparedArray (fs:Array Frame) : Array Frame := (prepare (centerVector fs)).toArray

theorem prepared_size (fs:Array Frame) : (preparedArray fs).size=fs.size := by
  simp only [preparedArray,Vector.size_toArray,full_rows,atlas_row_size]

theorem prepared_entry (fs:Array Frame) (i:Nat) (hi:i<fs.size) :
    (preparedArray fs)[i]! = (prepare (centerVector fs))[i]'(by simpa [full_rows,atlas_row_size] using hi) := by
  have hp:i<(preparedArray fs).size:=by rw [prepared_size];exact hi
  rw [getElem!_pos (preparedArray fs) i hp]
  rfl

theorem centers_entry (fs:Array Frame) (i:Fin (fullG fs).rows.size) :
    (centerVector fs)[i]=fs[i.val]!.c0 := by
  change (centerVector fs)[i.val] = _
  unfold centerVector
  rw [Vector.getElem_map Frame.c0 i.isLt]
  exact congrArg Frame.c0 (framesVector_get fs i)

theorem prepared_centers_eq (fs:Array Frame) (hv:legalCenters (centerVector fs)) (i:Nat) (hi:i<fs.size) :
    fs[i]!.c0=(preparedArray fs)[i]!.c0 := by
  have hp:i<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hi
  rw [prepared_entry fs i hi]
  exact ((prepared_center _ hv ⟨i,hp⟩).trans (centers_entry fs ⟨i,hp⟩)).symm

theorem prepared_map_eq (fs:Array Frame) (hv:legalCenters (centerVector fs)) :
    ((preparedArray fs).map Frame.c0)=fs.map Frame.c0 := by
  apply Array.ext
  · simp [prepared_size]
  · intro i h1 h2
    have hi:i<fs.size:=by simpa using h2
    have hj:i<(preparedArray fs).size:=by rw [prepared_size];exact hi
    simp only [Array.getElem_map]
    rw [←getElem!_pos (preparedArray fs) i hj,←getElem!_pos fs i hi]
    exact (prepared_centers_eq fs hv i hi).symm

theorem prepare_same (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hn:(fs.toList.map Frame.c0).Nodup) (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one) :
    SameCenters fs (preparedArray fs) := by
  refine ⟨(prepared_size fs).symm,hn,?_,hg,?_,ho,?_,prepared_centers_eq fs hv⟩
  · have h:=congrArg Array.toList (prepared_map_eq fs hv)
    simp only [Array.toList_map] at h
    rw [h]
    exact hn
  · intro i hi
    have hp:i<fs.size:=by simpa [prepared_size] using hi
    have hpg:i<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hp
    rw [prepared_entry fs i hp]
    exact (prepared_good _ hv ⟨i,hpg⟩).1
  · intro i hi
    have hp:i<fs.size:=by simpa [prepared_size] using hi
    have hpg:i<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using hp
    rw [prepared_entry fs i hp]
    exact (prepared_good _ hv ⟨i,hpg⟩).2
end HyperbolicBugma.CanonicalGaugeGeometry

import FullGeometryShortExact
import ProtectedLookup
import FullAtlasStepLaws
import FullBridge
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.FullBridge
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def framesVector (fs : Array Frame) : Vector Frame (fullG fs).rows.size :=
  ⟨fs,by rw [full_rows,atlas_row_size]⟩

theorem framesVector_get (fs : Array Frame) (i : Fin (fullG fs).rows.size) :
    (framesVector fs)[i]=fs[i.val]! := by
  have hi : i.val<fs.size := by simpa [full_rows,atlas_row_size] using i.isLt
  rw [getElem!_pos fs i.val hi]
  rfl

theorem findIndex_sound (fs : Array Frame) (c : Vec) {i : Fin (fullG fs).rows.size}
    (h : findIndex (framesVector fs) c=some i) :
    i.val<fs.size ∧ fs[i.val]!.c0=c := by
  have hi:i.val<fs.size:=by simpa [full_rows,atlas_row_size] using i.isLt
  unfold findIndex at h
  have H:=beq_iff_eq.mp (List.find?_some (p:=fun k : Fin (fullG fs).rows.size => (framesVector fs)[k].c0==c) h)
  rw [framesVector_get] at H
  exact ⟨hi,H⟩

theorem findIndex_complete (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (c : Vec) (i : Fin (fullG fs).rows.size) (hc : fs[i.val]!.c0=c) :
    findIndex (framesVector fs) c=some i := by
  cases h:findIndex (framesVector fs) c with
  | none =>
    unfold findIndex at h
    have hi : i.val < (List.finRange (fullG fs).rows.size).length := by simpa using i.isLt
    have he : (List.finRange (fullG fs).rows.size)[i.val]=i := by
      rw [List.getElem_finRange hi]; apply Fin.ext; rfl
    have hm : i ∈ List.finRange (fullG fs).rows.size := by rw [←he]; exact List.getElem_mem hi
    have H:=List.find?_eq_none.mp h i hm
    rw [framesVector_get,hc] at H
    simp at H
  | some j =>
    have H:=findIndex_sound fs c h
    have hi:i.val<fs.size:=by simpa [full_rows,atlas_row_size] using i.isLt
    have hj:=array_center_inj hn H.1 hi (H.2.trans hc.symm)
    simp [Fin.ext hj]

theorem findIndex_centerIndex (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (c : Vec) :
    (findIndex (framesVector fs) c).map Fin.val=centerIndex (fullG fs).rows c := by
  cases h:findIndex (framesVector fs) c with
  | none =>
    cases he:centerIndex (fullG fs).rows c with
    | none => rfl
    | some j =>
      have H:=centerIndex_sound (fs:=fs) (by simpa [full_rows] using he)
      have hj:j<(fullG fs).rows.size:=by simpa [full_rows,atlas_row_size] using H.1
      have hh:=findIndex_complete fs hn c ⟨j,hj⟩ H.2
      rw [h] at hh
      contradiction
  | some i =>
    have H:=findIndex_sound fs c h
    have he:=centerIndex_complete hn H.1 H.2
    simpa [full_rows] using he.symm

end HyperbolicBugma.ActualInputStep

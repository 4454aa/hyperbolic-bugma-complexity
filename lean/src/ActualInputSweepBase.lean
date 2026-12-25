import ActualInputMove
import GaugeSweepBase
import CenteredTransport
import DihedralFrame
import RestrictedEvents
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.FullBridge HyperbolicBugma.BaseAlgebra HyperbolicBugma.Periodic
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem base_apply (fs : Array Frame) (p : Fin (fullG fs).rows.size) (d h : Facing) (v : Vec) :
    baseTransform (fullG fs).rows[p.val]! d.val h.val v=
      shift (base ((framesVector fs)[p]) d h) v := by
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  have H : frameOf (fullG fs).rows[p.val]! = fs[p.val]! := by
    change frameOf (fromFrames fs).rows[p.val]! = _
    rw [fastRow_at _ _ hp,frameOf_fastRow]
  rw [baseTransform_frame,H,base_eq,framesVector_get]

theorem frames_adjacent (fs : Array Frame) (hg : ∀ p<fs.size,gramValid fs[p]! =true)
    (p : Fin (fullG fs).rows.size) (d h : Facing) (q : Fin (fullG fs).rows.size)
    (F : Frame) (v : Vec) (hF : gramValid F=true)
    (hc : shift (base ((framesVector fs)[p]) d h) F.c0=fs[q.val]!.c0)
    (hv : v∈neighborsOf F) :
    shift (base ((framesVector fs)[p]) d h) v∈neighborsOf fs[q.val]! := by
  have hp:p.val<fs.size:=by simpa [full_rows,atlas_row_size] using p.isLt
  have hq:q.val<fs.size:=by simpa [full_rows,atlas_row_size] using q.isLt
  let B:=base ((framesVector fs)[p]) d h
  have hgB:gramValid B=true:=baseGram _ _ _ (by rw [framesVector_get]; exact hg _ hp)
  let G:=compose B F
  have hgG:gramValid G=true:=compose_gram _ _ hgB hF
  have he:fs[q.val]!.c0=G.c0:=hc.symm
  have hm:shift B v∈neighborsOf G:=by
    rw [show G=compose B F from rfl,neighbors_shift]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  obtain ⟨j,rev,H⟩:=dihedral_frame_neighbors fs[q.val]! G (hg _ hq) hgG he
  obtain ⟨i,hi,hiv⟩:=List.mem_iff_getElem.mp hm
  have hi4:i<4:=by simpa [neighborsOf] using hi
  have hh:=H i hi4
  rw [getElem!_pos (neighborsOf G) i hi,hiv] at hh
  have hj:gaugeDir j rev i<(neighborsOf fs[q.val]!).length:=by
    simp only [neighborsOf,List.length_cons,List.length_nil]
    cases rev <;> simp [gaugeDir] <;> omega
  rw [getElem!_pos (neighborsOf fs[q.val]!) (gaugeDir j rev i) hj] at hh
  change shift B v ∈ neighborsOf fs[q.val]!
  rw [hh]
  exact List.getElem_mem hj

theorem touched1_valid : ∀ F∈touched1,gramValid F=true := by native_decide
theorem touched2_valid : ∀ F∈touched2,gramValid F=true := by native_decide

end HyperbolicBugma.ActualInputStep

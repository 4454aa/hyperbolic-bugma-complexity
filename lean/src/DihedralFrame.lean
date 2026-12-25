import FramePorts
import ChartMove
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse HyperbolicBugma.SweepBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.FrameUniqueness

/-- Reflection fixes the northern axis and exchanges east/west. It is an
exact integral Lorentz frame, not a floating-point matrix. -/
def reflectFrame : Frame := ⟨unitK,Vec.scale ⟨-1,0⟩ unitX,unitY⟩
def dihedralFrame (j : Fin 4) (rev : Bool) : Frame :=
  if rev then compose (rotationFrame j) reflectFrame else rotationFrame j

def gaugeDir (j : Fin 4) (rev : Bool) (d : Nat) := (j.val+(if rev then (4-d)%4 else d))%4

theorem axis_dihedral_check_aux : ∀ a b : Fin 4, dot (axis a) (axis b)=Phi.zero →
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 0 false ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 1 false ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 2 false ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 3 false ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 0 true ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 1 true ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 2 true ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame 3 true := by decide

theorem axis_dihedral_check (a b : Fin 4) (h : dot (axis a) (axis b)=Phi.zero) :
    ∃ j : Fin 4, ∃ rev : Bool, (⟨unitK,axis a,axis b⟩ : Frame)=dihedralFrame j rev := by
  rcases axis_dihedral_check_aux a b h with h|h|h|h|h|h|h|h
  · exact ⟨0,false,h⟩
  · exact ⟨1,false,h⟩
  · exact ⟨2,false,h⟩
  · exact ⟨3,false,h⟩
  · exact ⟨0,true,h⟩
  · exact ⟨1,true,h⟩
  · exact ⟨2,true,h⟩
  · exact ⟨3,true,h⟩

/-- Any two exact Gram frames at the same center differ by one of the eight
dihedral symmetries, including the mirrored lock placements. -/
theorem same_center_dihedral (F G : Frame) (hf : gramValid F=true) (hg : gramValid G=true)
    (hcenter : F.c0=G.c0) : ∃ j : Fin 4, ∃ rev : Bool,G=compose F (dihedralFrame j rev) := by
  let H := compose (invFrame F) G
  have h0 : H.c0=unitK := by
    change shift (invFrame F) G.c0=unitK
    rw [←hcenter,←show shift F unitK=F.c0 from congrArg Frame.c0 (compose_unit_right F)]
    rw [invFrame_action,inverseShift_shift_general F _ hf]
  obtain ⟨g00,g11,g22,g01,g02,g12⟩ := of_decide_eq_true hg
  have h1 : H.c1.k=Phi.zero := by
    change (shift (invFrame F) G.c1).k=_
    rw [invFrame_action]
    change dot F.c0 G.c1=_
    rw [hcenter,g01]
  have h2 : H.c2.k=Phi.zero := by
    change (shift (invFrame F) G.c2).k=_
    rw [invFrame_action]
    change dot F.c0 G.c2=_
    rw [hcenter,g02]
  have hq1 : dot H.c1 H.c1=⟨0,-1⟩ := by
    change dot (shift (invFrame F) G.c1) (shift (invFrame F) G.c1)=_
    rw [invFrame_action,inverse_preserves_dot F hf,g11]
  have hq2 : dot H.c2 H.c2=⟨0,-1⟩ := by
    change dot (shift (invFrame F) G.c2) (shift (invFrame F) G.c2)=_
    rw [invFrame_action,inverse_preserves_dot F hf,g22]
  obtain ⟨i,hi⟩ := tangent_axis H.c1 h1 hq1
  obtain ⟨j,hj⟩ := tangent_axis H.c2 h2 hq2
  have horth : dot (axis i) (axis j)=Phi.zero := by
    rw [← hi,← hj]
    change dot (shift (invFrame F) G.c1) (shift (invFrame F) G.c2)=_
    rw [invFrame_action F G.c1,invFrame_action F G.c2,inverse_preserves_dot F hf,g12]
  have he : H=⟨unitK,axis i,axis j⟩ := frame_ext h0 hi hj
  obtain ⟨k,rev,hk⟩:=axis_dihedral_check i j horth
  have hrot : H=dihedralFrame k rev := he.trans hk
  refine ⟨k,rev,?_⟩
  rw [←hrot]
  unfold H
  rw [←compose_assoc,invFrame_right F hf,compose_unit_left]

theorem dihedral_neigh_checked : ∀ j : Fin 4, ∀ rev : Bool, ∀ d : Fin 4,
    (neighborsOf (dihedralFrame j rev))[d.val]! =
      (neighborsOf origin)[gaugeDir j rev d.val]! := by decide

theorem dihedral_neighbor (F : Frame) (j : Fin 4) (rev : Bool) {d : Nat} (hd : d<4) :
    (neighborsOf (compose F (dihedralFrame j rev)))[d]! =
      (neighborsOf F)[gaugeDir j rev d]! := by
  rw [neighbors_shift]
  have hlen : d<(neighborsOf (dihedralFrame j rev)).length := by simp [neighborsOf];omega
  rw [getElem!_pos ((neighborsOf (dihedralFrame j rev)).map (shift F)) d (by simpa using hlen),List.getElem_map]
  rw [←getElem!_pos (neighborsOf (dihedralFrame j rev)) d hlen,dihedral_neigh_checked j rev ⟨d,hd⟩]
  have he : gaugeDir j rev d<(neighborsOf origin).length := by simp [gaugeDir,neighborsOf];omega
  have h := neighbors_shift F origin
  have h0 : compose F origin=F := by exact compose_unit_right F
  rw [h0] at h
  rw [h,getElem!_pos ((neighborsOf origin).map (shift F)) (gaugeDir j rev d) (by simpa using he),List.getElem_map]
  rw [getElem!_pos (neighborsOf origin) (gaugeDir j rev d) he]

theorem gaugeDir_bij (j : Fin 4) (rev : Bool) {a b : Nat} (ha : a<4) (hb : b<4)
    (h : gaugeDir j rev a=gaugeDir j rev b) : a=b := by
  cases rev <;> simp [gaugeDir] at h <;> omega

theorem dihedral_frame_neighbors (F G : Frame) (hf : gramValid F=true) (hg : gramValid G=true)
    (hcenter : F.c0=G.c0) : ∃ j : Fin 4, ∃ rev : Bool,∀ d<4,
    (neighborsOf G)[d]! = (neighborsOf F)[gaugeDir j rev d]! := by
  obtain ⟨j,rev,rfl⟩:=same_center_dihedral F G hf hg hcenter
  exact ⟨j,rev,fun d hd=>dihedral_neighbor F j rev hd⟩

end HyperbolicBugma.GlobalGeometry

import GramInverse
import PhiUnits
import AddressEnumerate

namespace HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients HyperbolicBugma.PhiUnits
open HyperbolicBugma.GramInverse HyperbolicBugma.SweepBound HyperbolicBugma.RoomTransport
open HyperbolicBugma.AddressEnumerate

def axis (i : Fin 4) : Vec := rotate i.val unitX
def rotationFrame (i : Fin 4) : Frame := ⟨unitK,rotate i.val unitX,rotate i.val unitY⟩

theorem phi_cancel {a b : Phi} (h : phi.mul a=phi.mul b) : a=b := by
  have ha := congrArg Phi.a h
  have hb := congrArg Phi.b h
  apply phi_ext <;> simp [Phi.mul,phi] at * <;> omega

theorem tangent_axis (v : Vec) (hk : v.k=Phi.zero) (hv : dot v v=⟨0,-1⟩) :
    ∃ i : Fin 4, v=axis i := by
  have hg := gram_tangent v hv
  rw [hk] at hg
  have h1 : (AddressCoefficients.sq Phi.zero).add phi=phi := by decide
  rw [h1] at hg
  have h0 : phi.mul Phi.one=phi := by decide
  have h := phi_cancel (hg.trans h0.symm)
  rcases unit_pair v.x v.y h with h|h|h|h
  · exact ⟨0,by apply vec_ext <;> simp [hk,h.1,h.2,axis,rotate,unitX]⟩
  · exact ⟨2,by apply vec_ext <;> simp [hk,h.1,h.2,axis,rotate,rotateOnce,unitX,neg,Phi.zero,Phi.one]⟩
  · exact ⟨1,by apply vec_ext <;> simp [hk,h.1,h.2,axis,rotate,rotateOnce,unitX,neg,Phi.zero,Phi.one]⟩
  · exact ⟨3,by apply vec_ext <;> simp [hk,h.1,h.2,axis,rotate,rotateOnce,unitX,neg,Phi.zero,Phi.one]⟩

theorem oriented_axis_check_aux : ∀ a b : Fin 4, det (⟨unitK,axis a,axis b⟩ : Frame)=Phi.one →
    (⟨unitK,axis a,axis b⟩ : Frame)=rotationFrame 0 ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=rotationFrame 1 ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=rotationFrame 2 ∨
    (⟨unitK,axis a,axis b⟩ : Frame)=rotationFrame 3 := by decide

theorem oriented_axis_check (a b : Fin 4) (h : det (⟨unitK,axis a,axis b⟩ : Frame)=Phi.one) :
    ∃ j : Fin 4, (⟨unitK,axis a,axis b⟩ : Frame)=rotationFrame j := by
  rcases oriented_axis_check_aux a b h with h|h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩
  · exact ⟨3,h⟩

theorem inverse_preserves_dot (A : Frame) (hg : gramValid A=true) (u v : Vec) :
    dot (inverseShift A u) (inverseShift A v)=dot u v := by
  have h := dot_shift A (inverseShift A u) (inverseShift A v) hg
  rw [inverseShift_right A u hg,inverseShift_right A v hg] at h
  exact h.symm

theorem same_center_rotation (F G : Frame) (hf : gramValid F=true) (hg : gramValid G=true)
    (hcenter : F.c0=G.c0) (hfd : det F=Phi.one) (hgd : det G=Phi.one) :
    ∃ j : Fin 4, G=compose F (rotationFrame j) := by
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
  have hd := congrArg det (invFrame_left F hf)
  rw [det_mul,det_unit,hfd,pmul_one] at hd
  have hdet : det H=Phi.one := by
    unfold H
    rw [det_mul,hd,hgd]
    decide
  have he : H=⟨unitK,axis i,axis j⟩ := frame_ext h0 hi hj
  rw [he] at hdet
  obtain ⟨k,hk⟩ := oriented_axis_check i j hdet
  have hrot : H=rotationFrame k := he.trans hk
  refine ⟨k,?_⟩
  rw [←hrot]
  unfold H
  rw [←compose_assoc,invFrame_right F hf,compose_unit_left]

/-- A resolver that accepts only positively oriented exact frames. -/
def resolveFrame (target : Vec) : Option Frame := enumerate target (fun F=>det F=Phi.one)

theorem resolveFrame_exists (target : Vec) (F : Frame) (ht : F.c0=target)
    (hg : gramValid F=true) (hd : det F=Phi.one) :
    (resolveFrame target).isSome=true := by
  exact enumerate_complete target _ F ht hg (by simp [hd])

theorem resolved_frame_equivalent {target : Vec} {F G : Frame}
    (ht : F.c0=target) (hf : gramValid F=true) (hd : det F=Phi.one)
    (hg : resolveFrame target=some G) : ∃ j : Fin 4, G=compose F (rotationFrame j) := by
  obtain ⟨hgt,hgg,hgd⟩ := enumerate_sound (extra:=fun F=>det F=Phi.one) hg
  exact same_center_rotation F G hf hgg (ht.trans hgt.symm) hd (by simpa using hgd)

end HyperbolicBugma.FrameUniqueness

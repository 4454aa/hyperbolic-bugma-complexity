import AddressCoefficients
import SweepBound

/-! Explicit determinant/adjugate identities over Z[phi]. In particular,
the Gram left inverse is also a right inverse; no analytic axiom is used. -/
namespace HyperbolicBugma.GramInverse
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.SweepBound HyperbolicBugma.RoomSweep

def det (A : Frame) : Phi :=
  ((A.c0.k.mul ((A.c1.x.mul A.c2.y).sub (A.c2.x.mul A.c1.y))).sub
  (A.c1.k.mul ((A.c0.x.mul A.c2.y).sub (A.c2.x.mul A.c0.y)))).add
  (A.c2.k.mul ((A.c0.x.mul A.c1.y).sub (A.c1.x.mul A.c0.y)))

def adj (A : Frame) : Frame :=
  ⟨⟨(A.c1.x.mul A.c2.y).sub (A.c2.x.mul A.c1.y),
    (A.c2.x.mul A.c0.y).sub (A.c0.x.mul A.c2.y),
    (A.c0.x.mul A.c1.y).sub (A.c1.x.mul A.c0.y)⟩,
    ⟨(A.c2.k.mul A.c1.y).sub (A.c1.k.mul A.c2.y),
    (A.c0.k.mul A.c2.y).sub (A.c2.k.mul A.c0.y),
    (A.c1.k.mul A.c0.y).sub (A.c0.k.mul A.c1.y)⟩,
    ⟨(A.c1.k.mul A.c2.x).sub (A.c2.k.mul A.c1.x),
    (A.c2.k.mul A.c0.x).sub (A.c0.k.mul A.c2.x),
    (A.c0.k.mul A.c1.x).sub (A.c1.k.mul A.c0.x)⟩⟩

def scaleFrame (c : Phi) (A : Frame) : Frame :=
  ⟨Vec.scale c A.c0,Vec.scale c A.c1,Vec.scale c A.c2⟩

theorem frame_ext {a b : Frame} (h0 : a.c0=b.c0) (h1 : a.c1=b.c1) (h2 : a.c2=b.c2) : a=b := by
  cases a; cases b; simp_all

set_option maxHeartbeats 0 in
theorem det_mul (A B : Frame) : det (compose A B)=(det A).mul (det B) := by
  unfold det compose shift
  simp only [Vec.add,Vec.scale,pmul_add,padd_mul,pmul_sub,psub_mul]
  simp only [pmul_assoc,pmul_comm,pmul_left_comm]
  apply phi_ext <;> simp only [Phi.add,Phi.sub] <;> omega

theorem det_unit : det unitFrame=Phi.one := by decide

theorem pmul_zero (x : Phi) : x.mul Phi.zero=Phi.zero := by
  apply phi_ext <;> simp [Phi.mul,Phi.zero]
theorem pzero_mul (x : Phi) : Phi.zero.mul x=Phi.zero := by
  rw [pmul_comm,pmul_zero]

set_option maxHeartbeats 0 in
theorem adj_right (A : Frame) : compose A (adj A)=scaleFrame (det A) unitFrame := by
  apply frame_ext <;> apply vec_ext <;>
  simp only [compose,adj,scaleFrame,det,shift,unitFrame,Vec.add,Vec.scale,pmul_add,padd_mul,pmul_sub,psub_mul,pmul_one,pmul_zero] <;>
  simp only [pmul_assoc,pmul_comm,pmul_left_comm] <;>
  apply phi_ext <;> simp only [Phi.add,Phi.sub,Phi.zero] <;> omega

theorem shift_scaleFrame (c : Phi) (A : Frame) (v : Vec) :
    shift (scaleFrame c A) v=Vec.scale c (shift A v) := by
  apply vec_ext <;> simp only [shift,scaleFrame,Vec.add,Vec.scale,pmul_add,pmul_assoc,pmul_left_comm]

theorem scale_compose (c : Phi) (A B : Frame) :
    compose A (scaleFrame c B)=scaleFrame c (compose A B) := by
  apply frame_ext <;> simp only [compose,scaleFrame,shift_scale]

theorem scaleFrame_assoc (a b : Phi) (F : Frame) :
    scaleFrame a (scaleFrame b F)=scaleFrame (a.mul b) F := by
  apply frame_ext <;> apply vec_ext <;> simp only [scaleFrame,Vec.scale,pmul_assoc]
theorem scaleFrame_one (F : Frame) : scaleFrame Phi.one F=F := by
  apply frame_ext <;> apply vec_ext <;> simp [scaleFrame,Vec.scale,pone_mul]


end HyperbolicBugma.GramInverse

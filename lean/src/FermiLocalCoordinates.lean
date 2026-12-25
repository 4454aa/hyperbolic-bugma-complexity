import FermiAxisNearest
import FermiVerticalRoute

namespace HyperbolicBugma.FermiLocalCoordinates
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.CoefficientBound HyperbolicBugma.AllCenters HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.StraightFrames
open HyperbolicBugma.FermiEdges HyperbolicBugma.FermiNearestRoute HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiStrip
open HyperbolicBugma.FermiTemplateSize HyperbolicBugma.FermiPositiveScaling HyperbolicBugma.FermiScaleMetric
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiVerticalRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.LocalGeometry HyperbolicBugma.CenterLattice HyperbolicBugma.ActualRouteFrames

def southFrame : Nat→Frame
  | 0=>origin
  | n+1=>compose (boost 2) (southFrame n)

def southBoost (v : Vec) : Vec := ⟨phi.mul (v.k.add v.y),v.x,v.k.add (phi.mul v.y)⟩

theorem south_action (v : Vec) : shift (boost 2) v=southBoost v := by
  have h : boost 2=(⟨⟨phi,Phi.zero,Phi.one⟩,unitX,⟨phi,Phi.zero,phi⟩⟩ : Frame) := by decide
  rw [h]
  unfold shift southBoost
  apply vec_ext <;> apply phi_ext <;> simp [Vec.add,Vec.scale,phi,Phi.mul,Phi.add,Phi.one,Phi.zero,unitX] <;> omega

theorem south_frame_explicit (j : Nat) :
    southFrame j=⟨⟨(axis j).c,Phi.zero,(axis j).s⟩,unitX,
      ⟨phi.mul (axis j).s,Phi.zero,(axis j).c⟩⟩ := by
  induction j with
  | zero=>decide
  | succ j ih=>
    change compose (boost 2) (southFrame j)=_
    rw [ih]
    apply frame_ext
    · change shift (boost 2) ⟨(axis j).c,Phi.zero,(axis j).s⟩=_
      rw [south_action]
      rfl
    · change shift (boost 2) unitX=unitX
      decide
    · change shift (boost 2) ⟨phi.mul (axis j).s,Phi.zero,(axis j).c⟩=_
      rw [south_action]
      unfold southBoost
      change (⟨phi.mul ((phi.mul (axis j).s).add (axis j).c),Phi.zero,
        (phi.mul (axis j).s).add (phi.mul (axis j).c)⟩ : Vec)=
        ⟨phi.mul ((axis j).c.add (phi.mul (axis j).s)),Phi.zero,
        phi.mul ((axis j).c.add (axis j).s)⟩
      apply vec_ext
      · rw [padd_comm]
      · rfl
      · change (phi.mul (axis j).s).add (phi.mul (axis j).c)=phi.mul ((axis j).c.add (axis j).s)
        rw [pmul_add,padd_comm]

theorem south_frame_gram (j : Nat) : gramValid (southFrame j)=true := by
  induction j with
  | zero=>exact origin_gram
  | succ j ih=>exact gram_compose _ _ (boost_gram 2) ih

theorem south_frame_det (j : Nat) : det (southFrame j)=Phi.one := by
  induction j with
  | zero=>exact origin_det
  | succ j ih=>change det (compose (boost 2) (southFrame j))=Phi.one; rw [det_mul,boost_det,ih]; decide

theorem south_center (j : Nat) : (southFrame j).c0=anchor 0 j := by
  rw [south_frame_explicit]
  unfold anchor fermi
  change (⟨(axis j).c,Phi.zero,(axis j).s⟩ : Vec)=
    ⟨Phi.one.mul (axis j).c,Phi.zero.mul (axis j).c,Phi.one.mul (axis j).s⟩
  rw [pone_mul,pmul_comm Phi.zero,FermiStrip.pmul_zero,pone_mul]

theorem south_frame_valid (j : Nat) : frameValid (southFrame j) := by
  refine ⟨south_frame_gram j,south_frame_det j,?_⟩
  rw [south_center]
  exact (anchor_actual 0 j).2.1

/-- Formula in the actual local orthonormal frame of an elevated row.
    The homogeneous denominator is t.d (the row axis denominator is 1). -/
theorem horizontal_local (t : LinePoint) (j : Nat) :
    inverseShift (southFrame j) (fermi t (axis j))=
      ⟨t.d.add ((AddressCoefficients.sq (axis j).c).mul (t.c.sub t.d)),
        t.s.mul (axis j).c,
        ((axis j).s.mul (axis j).c).mul (t.d.sub t.c)⟩ := by
  have hN := (axis j).norm
  rw [axis_d,show AddressCoefficients.sq Phi.one=Phi.one by decide] at hN
  have hN' : phi.mul (AddressCoefficients.sq (axis j).s)=(AddressCoefficients.sq (axis j).c).sub Phi.one := by
    rw [←hN]
    apply phi_ext <;> simp [Phi.sub] <;> omega
  rw [south_frame_explicit]
  unfold inverseShift fermi dot unitX
  dsimp only
  simp only [pmul_comm Phi.zero,FermiStrip.pmul_zero,FermiStrip.padd_zero,nn_zero_add]
  apply vec_ext
  · have h : phi.mul ((axis j).s.mul (t.d.mul (axis j).s))=
      (phi.mul (AddressCoefficients.sq (axis j).s)).mul t.d := by
        unfold AddressCoefficients.sq
        simp only [pmul_assoc,pmul_comm,pmul_left_comm]
    rw [h,hN',psub_mul,pone_mul,pmul_sub]
    unfold AddressCoefficients.sq
    simp only [pmul_assoc,pmul_comm,pmul_left_comm,pmul_sub]
    apply phi_ext <;> simp [Phi.sub,Phi.add] <;> omega
  · have h : (⟨1,-1⟩ : Phi).mul (Phi.zero.sub (phi.mul (Phi.one.mul (t.s.mul (axis j).c))))=
      t.s.mul (axis j).c := by
      rw [pmul_sub,FermiStrip.pmul_zero,pone_mul,←pmul_assoc]
      have he : (⟨1,-1⟩ : Phi).mul phi = ⟨-1,0⟩ := by decide
      rw [he]
      apply phi_ext <;> simp [Phi.sub,Phi.zero,Phi.mul] <;> omega
    exact h
  · have he : (⟨1,-1⟩ : Phi).mul phi = ⟨-1,0⟩ := by decide
    have hinner : (((phi.mul (axis j).s).mul (t.c.mul (axis j).c)).sub
        (phi.mul ((axis j).c.mul (t.d.mul (axis j).s)))) =
      phi.mul (((axis j).s.mul (axis j).c).mul (t.c.sub t.d)) := by
      simp only [pmul_sub,pmul_assoc,pmul_comm,pmul_left_comm]
    change (⟨1,-1⟩ : Phi).mul (((phi.mul (axis j).s).mul (t.c.mul (axis j).c)).sub
        (phi.mul ((axis j).c.mul (t.d.mul (axis j).s)))) = _
    rw [hinner,←pmul_assoc,he,pmul_sub,pmul_sub]
    simp only [pmul_sub]
    apply phi_ext <;> simp [Phi.sub,Phi.mul] <;> omega

end HyperbolicBugma.FermiLocalCoordinates

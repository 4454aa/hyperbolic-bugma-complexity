import FermiMirroredShoulder
import FermiHighRowShoulder
import FermiHorizontalAttachSplit
namespace HyperbolicBugma.FermiRightEndpoint
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHighRowShoulder HyperbolicBugma.FermiLocalShoulder HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.GramInverse HyperbolicBugma.SweepBound HyperbolicBugma.FermiMirroredShoulder
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.ActualRouteFrames HyperbolicBugma.FermiAnyChartAttach
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts

theorem right_sample_factor (n m : Int) :
    (paramC ((Z m).mul A) (Z n)).sub (phi.mul (paramS ((Z m).mul A) (Z n))) =
      (Z (n-m)).mul ((Z n).sub ((phi.mul (sq A)).mul (Z m))) := by
  unfold paramC paramS sq A
  apply phi_ext <;> simp [Z,Phi.mul,Phi.add,Phi.sub,phi,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;>
    simp only [show n*(m*(-3))=(-3)*(n*m) by ac_rfl,
      show m*(m*(-3))=(-3)*(m*m) by ac_rfl,
      show m*(-m*2)=-(2*(m*m)) by simp [Int.neg_mul,Int.mul_neg]; ac_rfl,
      show n*(-m*2)=-(2*(n*m)) by simp [Int.neg_mul,Int.mul_neg]; ac_rfl,
      show -m*(-m)=m*m by rw [Int.neg_mul,Int.mul_neg,Int.neg_neg],
      show n*(-(m*2))=-(2*(n*m)) by simp [Int.mul_neg]; ac_rfl,
      show m*(-(m*2))=-(2*(m*m)) by simp [Int.mul_neg]; ac_rfl,
      show m*(m*4)=4*(m*m) by ac_rfl,
      show n*(m*4)=4*(n*m) by ac_rfl] <;> omega

theorem right_sample_positive {n m : Int} (hn : 0<n) (hm : 0≤m) (hmn : m<n) :
    let t:=boostSample n m hn hm (by omega)
    (t.c.sub (phi.mul t.s)).positive=true := by
  dsimp only
  rw [show ((boostSample n m hn hm (by omega)).c.sub (phi.mul (boostSample n m hn hm (by omega)).s))=
     (paramC ((Z m).mul A) (Z n)).sub (phi.mul (paramS ((Z m).mul A) (Z n))) by rfl,
    right_sample_factor]
  have h1 := le_mul_right (lt_le A_small) (integer_nn m hm)
  rw [show Z 1=Phi.one by rfl,pone_mul] at h1
  have h2 := le_trans_lt h1 (lt_z hmn)
  exact positive_mul (integer_pos (n-m) (by omega)) h2

def mirrorLine (t : LinePoint) : LinePoint :=
  ⟨t.c,pneg t.s,t.d,t.dpos,t.cpos,by rw [HyperbolicBugma.CenterLattice.square_neg]; exact t.norm⟩

theorem right_local_x_positive {n m : Int} (hn : 0<n) (hm : 0≤m) (hmn : m<n) :
    (mirrorLine (retreat (boostSample n m hn hm (by omega)))).s.positive=true := by
  have h:=right_sample_positive hn hm hmn
  dsimp only at h
  change (pneg (((phi.mul (boostSample n m hn hm (by omega)).s)).sub (boostSample n m hn hm (by omega)).c)).positive=true
  unfold pneg
  have he : Phi.zero.sub ((phi.mul (boostSample n m hn hm (by omega)).s).sub (boostSample n m hn hm (by omega)).c)=
      (boostSample n m hn hm (by omega)).c.sub (phi.mul (boostSample n m hn hm (by omega)).s) := by
    apply phi_ext <;> simp [Phi.zero,Phi.sub] <;> omega
  rwa [he]

theorem mirror_local (t : LinePoint) (j : Nat) :
    mirror true (localP t j)=localP (mirrorLine t) j := by
  unfold localP
  rw [horizontal_local,horizontal_local]
  apply vec_ext
  · rfl
  · change pneg (t.s.mul (axis j).c)=(pneg t.s).mul (axis j).c
    unfold pneg
    rw [psub_mul,pmul_comm Phi.zero,FermiStrip.pmul_zero]
  · rfl

def rightFrame (j : Nat) : Frame := compose (eastFrame 1) (southFrame j)

theorem right_frame_valid (j : Nat) : frameValid (rightFrame j) := by
  have h1:=east_frame_valid 1
  have h2:=south_frame_valid j
  refine ⟨gram_compose _ _ h1.1 h2.1,?_,?_⟩
  · unfold rightFrame
    rw [det_mul,h1.2.1,h2.2.1]
    decide
  · change (shift (eastFrame 1) (southFrame j).c0).k.positive=true
    exact (shift_future (eastFrame 1) h1 (valid_center_future h2)).1

theorem right_frame_action (j : Nat) (t : LinePoint) :
    shift (rightFrame j) (localP (retreat t) j)=fermi t (axis j) := by
  unfold rightFrame localP
  rw [←shift_compose,inverseShift_right (southFrame j) _ (south_frame_gram j)]
  rw [show eastFrame 1=boost 1 by decide,east_boost_action,←fermi_advance_x,advance_retreat]

theorem right_chart_local (j : Nat) (t : LinePoint) :
    chartInv (rightFrame j) true (fermi t (axis j))=localP (mirrorLine (retreat t)) j := by
  unfold chartInv
  rw [←right_frame_action j t, inverseShift_shift_general (rightFrame j) _ (right_frame_valid j).1,mirror_local]

theorem right_far_transfer (j : Nat) (t : LinePoint) {C : Int}
    (hf : farSq C (anchor 1 j) (fermi t (axis j))) :
    farSq C (anchor 0 j) (fermi (retreat t) (axis j)) := by
  have he : xTranslate 1 (fermi (retreat t) (axis j))=fermi t (axis j) := by
    change eastBoost (fermi (retreat t) (axis j))=_
    rw [←fermi_advance_x,advance_retreat]
  rw [anchor_translate 1 j,←he] at hf
  unfold farSq at hf
  rwa [translate_dot,translate_dot,translate_dot] at hf

/-- At any nonterminal horizontal exit sample whose distance to the
    right anchor exceeds the chosen radius, the mirror shoulder joins
    the correct actual west ray of that anchor, not a left-facing copy. -/
theorem right_shoulder_at (j m : Nat) (hj : 0<j) (hm : m<subdivisions j)
    {C B L : Int} (hC : 1≤C) (hL : 0≤L) (hmargin : 4096*L≤B)
    (hBC : B*B≤2*(C-1)) (hf : farSq C (anchor 1 j) (point j m)) :
    ∃ k xs,Route originalEdge (nearest (point j m)) (chartMap (rightFrame j) true (eastCenter k)) xs ∧
       ∀ w∈xs,dot w w=Phi.one ∧ Future w ∧
         ∀ v : Vec,Future v→(RoomSweep.inverseShift (rightFrame j) v).x=Phi.zero→¬closeSq L w v := by
  let t:=boostSample (subdivisions j) m (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have he : point j m=fermi t (axis j) := point_direct j m (by omega)
  have hloc : chartInv (rightFrame j) true (point j m)=localP (mirrorLine (retreat t)) j := by rw [he,right_chart_local]
  have hT : (mirrorLine (retreat t)).s.positive=true := right_local_x_positive (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
  have hfar' : farSq C (anchor 1 j) (fermi t (axis j)) := by rwa [←he]
  have htFar := right_far_transfer j t hfar'
  have hgap := local_far_k (retreat t) j (by omega : 0<C) htFar
  have hgap' : Lt ((Z C).mul (mirrorLine (retreat t)).d) (localP (mirrorLine (retreat t)) j).k := by
    rw [←mirror_local]
    exact hgap
  have htrans := localP_transverse (mirrorLine (retreat t)) j hBC hgap'
  have hvalid:=point_valid j m
  apply either_shoulder (rightFrame j) (right_frame_valid j) true (point j m)
    (sample_future hvalid.1 hvalid.2) hvalid.2
  · rw [hloc]
    exact localP_x _ j hT
  · rw [hloc]
    exact local_y_neg _ j hT hj
  · exact hL
  · exact hmargin
  · rwa [hloc]

end HyperbolicBugma.FermiRightEndpoint

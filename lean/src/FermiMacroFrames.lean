import CardinalRayGap
import FermiAllColumns

namespace HyperbolicBugma.FermiMacroFrames
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumnLine
open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)


open HyperbolicBugma.FermiGridSources (line_c_monoN)
open HyperbolicBugma.FermiStripClearance (line_axis_distance)
open HyperbolicBugma.FermiAxisNearest


open HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiVerticalRoute


open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiEdges HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiShoulderShell
open HyperbolicBugma.ActualArmTransport (transport_route shift_close shift_future)
open HyperbolicBugma.OriginGuard (far_symm)
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiLocalExtension

open HyperbolicBugma.CardinalRayGap HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames
open HyperbolicBugma.FrameUniqueness (rotationFrame)
open HyperbolicBugma.ActualRouteFrames (frameValid)

def macroFrame (i j : Nat) : Frame := compose (eastFrame i) (southFrame j)

theorem east_frame_action_all (i : Nat) (v : Vec) : shift (eastFrame i) v=xTranslate i v := by
  induction i with
  | zero=>
    change shift origin v=v
    apply vec_ext <;> apply phi_ext <;> simp [shift,origin,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.one,Phi.zero,unitK,unitX,unitY]
  | succ i ih=>
    change shift (compose (boost 1) (eastFrame i)) v=eastBoost (xTranslate i v)
    rw [←shift_compose,ih,east_boost_action]

theorem macro_center (i j : Nat) : (macroFrame i j).c0=anchor i j := by
  unfold macroFrame
  change shift (eastFrame i) (southFrame j).c0=_
  rw [south_center,east_frame_action_all]
  exact (anchor_translate i j).symm

theorem macro_valid (i j : Nat) : frameValid (macroFrame i j) := by
  have he:=east_frame_valid i
  have hs:=south_frame_valid j
  refine ⟨gram_compose _ _ he.1 hs.1,?_,?_⟩
  · unfold macroFrame
    rw [det_mul,he.2.1,hs.2.1]
    decide
  · rw [macro_center]
    exact (anchor_actual i j).2.1

theorem south_frame_add (j n : Nat) : southFrame (j+n)=compose (southFrame j) (southFrame n) := by
  induction j with
  | zero=>
    change southFrame (0+n)=compose origin (southFrame n)
    simp only [Nat.zero_add]
    apply frame_ext <;> simp [compose,shift,origin,unitK,unitX,unitY,Vec.add,Vec.scale,Phi.mul,Phi.one,Phi.zero,Phi.add]
  | succ j ih=>
    rw [show j+1+n=(j+n)+1 by omega]
    change compose (boost 2) (southFrame (j+n))=compose (compose (boost 2) (southFrame j)) (southFrame n)
    rw [ih,compose_assoc]

theorem south_card_ray (n : Nat) : shift (cardFrame 1) (eastCenter n)=anchor 0 n := by
  rw [cardinal_ray_vec]
  change shift (cardFrame 1) ⟨(axis n).c,(axis n).s,Phi.zero⟩=
    ⟨Phi.one.mul (axis n).c,Phi.zero.mul (axis n).c,Phi.one.mul (axis n).s⟩
  apply vec_ext <;> apply phi_ext <;>
    simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
      shift,Vec.add,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY] <;> omega

theorem north_card_ray (n : Nat) : shift (cardFrame 3) (eastCenter n)=
    ⟨(axis n).c,Phi.zero,pneg (axis n).s⟩ := by
  rw [cardinal_ray_vec]
  apply vec_ext <;> apply phi_ext <;>
    simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
      shift,Vec.add,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY] <;> omega

theorem north_cancel (n : Nat) : shift (southFrame n) (shift (cardFrame 3) (eastCenter n))=unitK := by
  rw [north_card_ray,south_frame_explicit]
  have hn:=(axis n).norm
  rw [axis_d,show AddressCoefficients.sq Phi.one=Phi.one by decide] at hn
  apply vec_ext <;> apply phi_ext <;>
    simp [shift,Vec.add,Vec.scale,pneg,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,AddressCoefficients.sq,
      Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] at hn ⊢ <;>
    try omega
  all_goals
    first
    | have h:=congrArg Phi.a hn; omega
    | have h:=congrArg Phi.b hn; omega

/-- The fixed local south ray at any chart anchor is literally the
    global vertical Fermi anchor sequence, with no snapping. -/
theorem macro_south_ray (i j n : Nat) : shift (macroFrame i j) (shift (cardFrame 1) (eastCenter n))=anchor i (j+n) := by
  rw [south_card_ray,←south_center,macroFrame,←shift_compose]
  have he : shift (southFrame j) (southFrame n).c0=(southFrame (j+n)).c0 := by
    rw [south_frame_add]
    rfl
  rw [he,south_center,east_frame_action_all]
  exact (anchor_translate i (j+n)).symm

theorem macro_north_ray (i j n : Nat) : shift (macroFrame i (j+n)) (shift (cardFrame 3) (eastCenter n))=anchor i j := by
  unfold macroFrame
  rw [←shift_compose,south_frame_add,←shift_compose,north_cancel,shift_unit_center,south_center,east_frame_action_all]
  exact (anchor_translate i j).symm

end HyperbolicBugma.FermiMacroFrames

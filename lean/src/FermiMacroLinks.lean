import FermiMacroFrames
import FermiRayCutoff

namespace HyperbolicBugma.FermiMacroLinks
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


open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiRayCutoff
open HyperbolicBugma.FermiMirroredShoulder (chartMap mirror)
open HyperbolicBugma.FermiRightEndpoint (rightFrame)
open HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiUnitLine
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)

theorem east_card_identity (n : Nat) : shift (cardFrame 0) (eastCenter n)=eastCenter n := by
  have he : cardFrame 0=origin:=by decide
  rw [he]
  apply vec_ext <;> apply phi_ext <;> simp [shift,origin,Vec.add,Vec.scale,Phi.mul,Phi.add,Phi.one,Phi.zero,unitK,unitX,unitY]

theorem west_card_mirror (n : Nat) : shift (cardFrame 2) (eastCenter n)=mirror true (eastCenter n) := by
  rw [cardinal_ray_vec]
  apply vec_ext <;> apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
      shift,Vec.add,Vec.scale,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,mirror] <;> omega

theorem east_frame_add (i n : Nat) : eastFrame (i+n)=compose (eastFrame i) (eastFrame n) := by
  induction i with
  | zero=>
    change eastFrame (0+n)=compose origin (eastFrame n)
    simp only [Nat.zero_add]
    apply frame_ext <;> simp [compose,shift,origin,unitK,unitX,unitY,Vec.add,Vec.scale,Phi.mul,Phi.one,Phi.zero,Phi.add]
  | succ i ih=>
    rw [show i+1+n=(i+n)+1 by omega]
    change compose (boost 1) (eastFrame (i+n))=compose (compose (boost 1) (eastFrame i)) (eastFrame n)
    rw [ih,compose_assoc]

theorem macro_east (i j n : Nat) :
    shift (macroFrame i j) (shift (cardFrame 0) (eastCenter n))=
    xTranslate i (shift (southFrame j) (eastCenter n)) := by
  rw [east_card_identity,macroFrame,←shift_compose,east_frame_action_all]

theorem macro_west (i j n : Nat) :
    shift (macroFrame (i+1) j) (shift (cardFrame 2) (eastCenter n))=
    xTranslate i (chartMap (rightFrame j) true (eastCenter n)) := by
  rw [west_card_mirror,macroFrame,east_frame_add,compose_assoc,←shift_compose,east_frame_action_all]
  rfl

/-- The central vertical wire is an exact subsegment of one Fermi
    column, with both endpoints on the prescribed cardinal rays of
    adjacent macro-grid modules. -/
theorem macro_vertical_link (i j D V : Nat) (hDV : 2*V≤D) :
    Route originalEdge
      (shift (macroFrame i j) (shift (cardFrame 1) (eastCenter V)))
      (shift (macroFrame i (j+D)) (shift (cardFrame 3) (eastCenter V)))
      (verticalList i (j+V) (D-2*V)) := by
  rw [macro_south_ray]
  have he : j+D=(j+(D-V))+V := by omega
  rw [he,macro_north_ray]
  have h:=vertical_route i (j+V) (D-2*V)
  rw [show j+V+(D-2*V)=j+(D-V) by omega] at h
  exact h

/-- Distinct Fermi columns at high fixed rows are arbitrarily
    separated, without wasting horizontal cells on large spacing. -/
theorem high_columns_far {i q j r k : Nat} {K : Int}
    (hd : i≠q) (hK0 : 0<K) (hK : 2*K<(2:Int)^k) (hj : 2*k≤j) :
    farSq K (anchor i j) (anchor q r) := by
  unfold anchor
  apply high_gap_far hK0
  · by_cases h : i<q
    · have hg:=line_axis_unit_gap (i:=q) (q:=i) (t:=axis 0) unit_axis0 (by omega)
      change Le (phi.mul ((axis i).d.mul (axis q).d)) (lineDot (axis i) (axis q)) at hg
      exact hg
    · have hg:=line_axis_unit_gap (i:=i) (q:=q) (t:=axis 0) unit_axis0 (by omega)
      change Le (phi.mul ((axis q).d.mul (axis i).d)) (lineDot (axis q) (axis i)) at hg
      rwa [lineDot_symm,pmul_comm (axis q).d] at hg
  · have h:=advance_lower_long hj axisOrigin unit_axis0.1
    rw [axis_d,pmul_one]
    change Le ((Z (2^k)).mul Phi.one) (axis j).c at h
    rw [pmul_one] at h
    exact lt_trans_le (lt_z hK) h

end HyperbolicBugma.FermiMacroLinks

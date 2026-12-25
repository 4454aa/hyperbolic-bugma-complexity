import FermiStrongGridScale
import FermiHalfspaceRoute

namespace HyperbolicBugma.FermiStrongGridHorizontal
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


open HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.CutExtendedArms HyperbolicBugma.OldPrefixRadiusBound


open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.FermiAllColumns HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.FermiStripClearance (RowTube horizontal_mem_row)

structure HorizontalTemplate (S : GridScale) (j : Nat) where
  east : Nat
  west : Nat
  cells : List Vec
  route : Route originalEdge (shift (southFrame (S.row j)) (eastCenter east))
    (chartMap (rightFrame (S.row j)) true (eastCenter west)) cells
  eFar : ¬closeSq ((2^29)*S.R) unitK (eastCenter east)
  wFar : ¬closeSq ((2^29)*S.R) unitK (eastCenter west)
  eNear : closeSq (6144*((2^39)*S.R)) unitK (eastCenter east)
  wNear : closeSq (6144*((2^39)*S.R)) unitK (eastCenter west)
  cellActual : ∀ u∈cells,Future u ∧ dot u u=Phi.one
  cellTube : ∀ u∈cells,UnitTube ((2^64)*S.R) 0 (S.row j) u
  cellRow : ∀ u∈cells,RowTube ((2^64)*S.R) (S.row j) u
  cellExterior : ∀ u∈cells,¬closeSq ((2^29)*S.R) (anchor 0 (S.row j)) u ∧
    ¬closeSq ((2^29)*S.R) (anchor 1 (S.row j)) u
  cellAxes : ∀ u∈cells,∀ v,Future v→
    ((inverseShift (southFrame (S.row j)) v).x=Phi.zero∨
      (inverseShift (rightFrame (S.row j)) v).x=Phi.zero)→¬closeSq (4^9) u v
  cellVertClear : ∀ i,∀ u∈cells,∀ q r,¬closeSq (4^9) (xTranslate i u) (anchor q r)

theorem choose_horizontal_template (S : GridScale) (j : Nat) : Nonempty (HorizontalTemplate S j) := by
  let R:=S.R
  let A:=(2^29:Int)*R
  let C:=(2^39:Int)*R
  let U:=6144*C
  let P:=(2^64:Int)*R
  let G:=2*U*(4^9)
  let D:=G*G+1
  let B:=(4096:Int)*(4^9)
  let r:=S.row j
  have hRT:=S.hRT
  have hT:=S.hT
  have hRpos : 1≤R := by dsimp [R]; omega
  have hA : 0≤A := by dsimp [A]; omega
  have hC : 1≤C := by dsimp [C]; omega
  have hU : 0<U := by dsimp [U]; omega
  have hP : 0<P := by dsimp [P]; omega
  have hG : 0<G := by dsimp [G]; omega
  have hD : 1≤D := by dsimp [D]; have h:=Int.mul_nonneg (by omega : 0≤G) (by omega : 0≤G); omega
  have hBC : B*B≤2*(C-1) := by dsimp [B,C,R]; omega
  have hAC : 1024*A≤C:=by dsimp [A,C]; omega
  have hAD : 2*(6144*C)*A≤D := by
    have h1 : 2*U≤G:=by dsimp [G]; omega
    have h2 : A≤G:=by dsimp [G,U,C,A]; omega
    have hm1:=Int.mul_le_mul_of_nonneg_right h1 hA
    have hm2:=Int.mul_le_mul_of_nonneg_left h2 (by omega : 0≤G)
    have h:=Int.le_trans hm1 hm2
    change 2*U*A≤G*G+1
    omega
  have hG' : G*G≤2*(D-1):=by dsimp [D]; have :=Int.mul_nonneg (by omega : 0≤G) (by omega : 0≤G); omega
  have hOpp : 2*(6144*C)*(4^9)≤G:=by dsimp [G,U]; omega
  have hRow :=S.row_big j
  have hRowPos:=S.row_pos j
  obtain ⟨n,m,xs,hr,hnearL,hnearR,hprops⟩:=horizontal_radial_exterior_endpoints
    (j:=r) (k:=S.k) (C:=C) (B:=B) (L:=(4^9)) (D:=D) (G:=G) (A:=A)
    hC hRowPos S.kTrim hRow (by decide) (by decide) hBC hD S.kOpp hG' hOpp hA hAC hAD
  have hLeftF:=south_frame_valid r
  have hRightF:=right_frame_valid r
  have hLeftEq : shift (southFrame r) unitK=anchor 0 r:=by rw [shift_unit_center,south_center]
  have hRightEq : chartMap (rightFrame r) true unitK=anchor 1 r:=by
    unfold chartMap
    rw [show mirror true unitK=unitK by decide,shift_unit_center,right_frame_center]
  have hEndL := hprops _ (route_head_mem hr)
  have hEndR := hprops _ (endpoint_mem hr)
  have hEL : ¬closeSq A unitK (eastCenter n):=by
    intro h
    have hh:=(HyperbolicBugma.ActualArmTransport.shift_close (southFrame r) hLeftF.1 unitK (eastCenter n) A).mpr h
    rw [hLeftEq] at hh
    exact hEndL.2.2.2.2.1 hh
  have hER : ¬closeSq A unitK (eastCenter m):=by
    intro h
    have hh:=(chart_map_close (rightFrame r) hRightF true (C:=A) (u:=unitK) (v:=eastCenter m)).mpr h
    rw [hRightEq] at hh
    exact hEndR.2.2.2.2.2 hh
  have hNL : closeSq U unitK (eastCenter n):=by
    apply (HyperbolicBugma.ActualArmTransport.shift_close (southFrame r) hLeftF.1 unitK (eastCenter n) U).mp
    rwa [hLeftEq]
  have hNR : closeSq U unitK (eastCenter m):=by
    apply (chart_map_close (rightFrame r) hRightF true (C:=U) (u:=unitK) (v:=eastCenter m)).mp
    rwa [hRightEq]
  have hPR : 192≤P:=by dsimp [P]; omega
  have hPC : U≤P:=by dsimp [U,C,P]; omega
  refine ⟨⟨n,m,xs,hr,hEL,hER,hNL,hNR,?_,?_,?_,?_,?_,?_⟩⟩
  · intro u hu; exact ⟨(hprops u hu).2.1,(hprops u hu).1⟩
  · intro u hu
    exact horizontal_mem_unit hPR (by omega) hPC (hprops u hu).2.1 (hprops u hu).2.2.2.1
  · intro u hu
    exact horizontal_mem_row hPR (by omega) hPC (hprops u hu).2.1 (hprops u hu).2.2.2.1
  · intro u hu; exact (hprops u hu).2.2.2.2
  · intro u hu; exact (hprops u hu).2.2.1
  · intro i u hu q l
    let K:=4*P*P*(4^9)
    have hK : 0<K := by unfold K; exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hP) hP) (by decide)
    have hKS : 2*(2*P*(4^9))*1≤K := by
      unfold K
      have h1:=Int.mul_le_mul_of_nonneg_left (show 1≤P by omega) (show 0≤4*P by omega)
      rw [Int.mul_one] at h1
      have h2:=Int.mul_le_mul_of_nonneg_right h1 (by decide : (0:Int)≤(4^9))
      simpa only [Int.mul_one,←Int.mul_assoc] using h2
    exact horizontal_all_columns (i:=i) (j:=r) (k:=S.k) (C:=C) (R:=P) (L:=(4^9)) (K:=K)
      hPR (by omega) hPC (by decide) hK hKS S.kBig hRow (hprops u hu).2.1 (hprops u hu).2.2.1
      (hprops u hu).2.2.2.1 q l

end HyperbolicBugma.FermiStrongGridHorizontal

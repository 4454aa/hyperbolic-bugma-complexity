import FermiHighStripClear

namespace HyperbolicBugma.FermiAllColumns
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


open HyperbolicBugma.FermiHighStripClear HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiEndpointShell
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.StraightFrames HyperbolicBugma.FramePorts HyperbolicBugma.SweepBound

theorem left_axis_x_zero (j r : Nat) : (inverseShift (southFrame j) (anchor 0 r)).x=Phi.zero := by
  rw [south_frame_explicit]
  unfold inverseShift anchor fermi dot unitX
  simp only [FermiStrip.pmul_zero,FermiStrip.padd_zero,nn_zero_add,pmul_comm Phi.zero,show (axis 0).s=Phi.zero by rfl]
  decide

theorem right_axis_x_zero (j r : Nat) : (inverseShift (rightFrame j) (anchor 1 r)).x=Phi.zero := by
  have h : anchor 1 r=shift (eastFrame 1) (anchor 0 r) := by
    rw [anchor_translate,show eastFrame 1=boost 1 by decide,east_boost_action]
    rfl
  rw [h]
  have hh : shift (rightFrame j) (inverseShift (southFrame j) (anchor 0 r))=shift (eastFrame 1) (anchor 0 r) := by
    unfold rightFrame
    rw [←shift_compose,inverseShift_right (southFrame j) _ (south_frame_gram j)]
  rw [←hh,inverseShift_shift_general _ _ (right_frame_valid j).1]
  exact left_axis_x_zero j r

theorem axis_shift_anchor (i r : Nat) :
    xTranslate i (anchor 1 r)=anchor (i+1) r := by
  -- targeted statement of common x-translation
  change xTranslate i (fermi (axis 1) (axis r))=fermi (axis (i+1)) (axis r)
  rw [translate_fermi]
  change fermi (advanceN i (advanceN 1 axisOrigin)) _=fermi (advanceN (i+1) axisOrigin) _
  rw [advanceN_add]

/-- Full horizontal edge contract against every vertical chart center,
    not just well-separated foreign columns. This permits genuinely
    adjacent grid columns at one sufficiently elevated fixed row. -/
theorem horizontal_all_columns {i j k : Nat} {C R L K : Int}
    (hR : 192≤R) (hC : 0≤C) (hRC : 6144*C≤R) (hL : 0≤L)
    (hK0 : 0<K) (hKS : 2*(2*R*L)*1≤K) (hK : 2*K<(2:Int)^k) (hj : 2*k≤j)
    {w : Vec} (hw : Future w)
    (hInc : ∀ v : Vec,Future v→
       ((inverseShift (southFrame j) v).x=Phi.zero∨(inverseShift (rightFrame j) v).x=Phi.zero)→¬closeSq L w v)
    (hTube : (∃ p∈samples j 0 (subdivisions j),closeSq 192 w p) ∨
      closeSq (6144*C) (anchor 0 j) w ∨ closeSq (6144*C) (anchor 1 j) w) :
    ∀ q r,¬closeSq L (xTranslate i w) (anchor q r) := by
  intro q r
  by_cases hq : q=i
  · subst q
    rw [anchor_translate]
    exact fun h=>hInc _ (anchor_actual 0 r).2 (Or.inl (left_axis_x_zero j r)) ((translate_close i).mp h)
  by_cases hq' : q=i+1
  · subst q
    rw [←axis_shift_anchor]
    exact fun h=>hInc _ (anchor_actual 1 r).2 (Or.inr (right_axis_x_zero j r)) ((translate_close i).mp h)
  have hOff : i+2≤q∨q+1≤i:=by omega
  have hUnit:=unit_tube_translate i j (horizontal_mem_unit hR hC hRC hw hTube)
  have hz : ColTube 1 q (anchor q r):=⟨(anchor_actual q r).2,axis r,close_self _⟩
  exact high_unit_col_clear (by omega) (by decide) hL hK0 hKS hK hj hOff hUnit hz
end HyperbolicBugma.FermiAllColumns

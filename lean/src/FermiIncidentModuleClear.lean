import FermiGridSides
import CutProtectedExtendedArms

namespace HyperbolicBugma.FermiIncidentModuleClear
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


open HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiHighStripClear HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiStripClearance (row_tubes_clear col_tubes_clear row_tube_translate RowTube ColTube)


open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.FermiHighColumn
open HyperbolicBugma.FermiStripClearance (line_axis_distance)


open HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.SweepBound (inverseShift_shift_general)
open HyperbolicBugma.FermiMacroLinks


open HyperbolicBugma.FermiGridSides
open HyperbolicBugma.FermiHalfspaceRoute
open HyperbolicBugma.FermiHalfspace
open HyperbolicBugma.FermiHorizontalEnds
open HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.CardinalRayGap
open HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.SweepBound (inverseShift_shift_general)

theorem radial_exclusion {u v a : Vec} {R A L : Int}
    (hu : Future u) (hv : Future v) (ha : Future a)
    (hR : 0≤R) (hL : 0≤L) (hRA : 2*R*L≤A)
    (hvNear : closeSq R a v) (huFar : ¬closeSq A a u) :
    ¬closeSq L u v := by
  intro hc
  have h:=close_triangle ha hv hu hvNear (close_symm hc)
  exact huFar (close_mono ha hu (Int.mul_nonneg (by omega) hL) hRA h)

theorem wrong_cardinal_side (s : Fin 4) (n : Nat) (hs : s≠0) :
    NN (pneg (shift (cardFrame s) (eastCenter n)).x) := by
  rcases cardinal_cases s with rfl|rfl|rfl|rfl
  · exact False.elim (hs rfl)
  · rw [south_card_ray]
    change NN (pneg (Phi.zero.mul (axis n).c))
    rw [pmul_comm Phi.zero,FermiStrip.pmul_zero]
    exact Or.inl (by decide)
  · rw [west_card_mirror]
    change NN (pneg (pneg (eastCenter n).x))
    have he : pneg (pneg (eastCenter n).x)=(eastCenter n).x := by
      unfold pneg; apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rw [he,cardinal_ray_vec]
    exact axis_nonneg_s n
  · rw [north_card_ray]
    change NN (pneg Phi.zero)
    exact Or.inl (by decide)

theorem wrong_cardinal_mirror_side (s : Fin 4) (n : Nat) (hs : s≠2) :
    NN (pneg (mirror true (shift (cardFrame s) (eastCenter n))).x) := by
  rcases cardinal_cases s with rfl|rfl|rfl|rfl
  · rw [east_card_identity]
    change NN (pneg (pneg (eastCenter n).x))
    have he : pneg (pneg (eastCenter n).x)=(eastCenter n).x := by
      unfold pneg; apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rw [he,cardinal_ray_vec]
    exact axis_nonneg_s n
  · rw [south_card_ray]
    change NN (pneg (pneg (Phi.zero.mul (axis n).c)))
    rw [pmul_comm Phi.zero,FermiStrip.pmul_zero]
    exact Or.inl (by decide)
  · exact False.elim (hs rfl)
  · rw [north_card_ray]
    change NN (pneg (pneg Phi.zero))
    exact Or.inl (by decide)

/-- The full horizontal connector clears an old incident module's
    protected body, prefixes and annular arms, all of which lie in its
    small anchor ball. -/
theorem horizontal_old_module_clear {S : GridScale} {j : Nat} (H : HorizontalTemplate S j)
    {w v : Vec} (hw : w∈H.cells) (hv : Future v)
    (h : closeSq (768*S.R) (anchor 0 (S.row j)) v∨closeSq (768*S.R) (anchor 1 (S.row j)) v) :
    ¬closeSq (4^9) w v := by
  have hComp : 2*(768*S.R)*(4^9)≤(2^29)*S.R := by have :=grid_Ppos S; have :=S.hT; have :=S.hRT; omega
  rcases h with h|h
  · exact radial_exclusion (H.cellActual w hw).1 hv (anchor_actual 0 (S.row j)).2
      (by have :=S.hT; have :=S.hRT; omega) (by decide) hComp h (H.cellExterior w hw).1
  · exact radial_exclusion (H.cellActual w hw).1 hv (anchor_actual 1 (S.row j)).2
      (by have :=S.hT; have :=S.hRT; omega) (by decide) hComp h (H.cellExterior w hw).2

/-- At a left module the only outer cardinal continuation which may
    meet a horizontal connector is its intended east-facing ray. -/
theorem horizontal_wrong_left_ray_clear {S : GridScale} {j : Nat} (H : HorizontalTemplate S j)
    {w : Vec} (hw : w∈H.cells) {s : Fin 4} (hs : s≠0) (n : Nat) :
    ¬closeSq (4^9) w (shift (southFrame (S.row j)) (shift (cardFrame s) (eastCenter n))) := by
  let F:=southFrame (S.row j)
  have hF:=south_frame_valid (S.row j)
  let a:=chartInv F false w
  let b:=shift (cardFrame s) (eastCenter n)
  have hbF:=HyperbolicBugma.ActualArmTransport.shift_future _ (card_frame_valid s).1 (card_frame_valid s).2.2 (ray_actual n).2
  have hbN : dot b b=Phi.one := by unfold b; rw [dot_shift _ _ _ (card_frame_valid s).1]; exact (ray_actual n).1
  have haF:=chart_inv_future F hF false (H.cellActual w hw).1
  have haN : dot a a=Phi.one := by unfold a; rw [chart_inv_dot F hF]; exact (H.cellActual w hw).2
  have haSide : NN a.x := Or.inr (horizontal_left_side H w hw)
  have hbSide : NN (pneg b.x) := wrong_cardinal_side s n hs
  have hClear : ∀ v,Future v→v.x=Phi.zero→¬closeSq (4^9) a v := by
    intro v hv hx hc
    let q:=chartMap F false v
    have hq:=chart_map_future F hF false hv
    have haxis : (inverseShift F q).x=Phi.zero := by
      unfold q chartMap; rw [inverseShift_shift_general _ _ hF.1]; exact hx
    have he : chartInv F false q=v := chart_inv_map_same F hF false v
    rw [←he] at hc
    exact H.cellAxes w hw q hq (Or.inl haxis) ((chart_inv_close F hF false).mp hc)
  intro hc
  have hc':= (chart_inv_close F hF false (u:=w) (v:=shift F b)).mpr hc
  change closeSq (4^9) a (chartInv F false (chartMap F false b)) at hc'
  rw [chart_inv_map_same F hF false] at hc'
  exact opposite_halfspace_no_close (by decide) haF hbF haN hbN haSide hbSide hClear hc'

theorem horizontal_wrong_right_ray_clear {S : GridScale} {j : Nat} (H : HorizontalTemplate S j)
    {w : Vec} (hw : w∈H.cells) {s : Fin 4} (hs : s≠2) (n : Nat) :
    ¬closeSq (4^9) w (shift (rightFrame (S.row j)) (shift (cardFrame s) (eastCenter n))) := by
  let F:=rightFrame (S.row j)
  have hF:=right_frame_valid (S.row j)
  let a:=chartInv F true w
  let b:=shift (cardFrame s) (eastCenter n)
  let b':=mirror true b
  have hbF:=HyperbolicBugma.ActualArmTransport.shift_future _ (card_frame_valid s).1 (card_frame_valid s).2.2 (ray_actual n).2
  have hbN : dot b b=Phi.one := by unfold b; rw [dot_shift _ _ _ (card_frame_valid s).1]; exact (ray_actual n).1
  have hbF':=mirror_future true hbF
  have hbN' : dot b' b'=Phi.one:=by unfold b'; rwa [mirror_dot]
  have haF:=chart_inv_future F hF true (H.cellActual w hw).1
  have haN : dot a a=Phi.one := by unfold a; rw [chart_inv_dot F hF]; exact (H.cellActual w hw).2
  have haSide : NN a.x := Or.inr (horizontal_right_side H w hw)
  have hbSide : NN (pneg b'.x) := wrong_cardinal_mirror_side s n hs
  have hClear : ∀ v,Future v→v.x=Phi.zero→¬closeSq (4^9) a v := by
    intro v hv hx hc
    let q:=chartMap F true v
    have hq:=chart_map_future F hF true hv
    have haxis : (inverseShift F q).x=Phi.zero := by
      unfold q chartMap; rw [inverseShift_shift_general _ _ hF.1]; exact mirror_x_axis true hx
    have he : chartInv F true q=v := chart_inv_map_same F hF true v
    rw [←he] at hc
    exact H.cellAxes w hw q hq (Or.inr haxis) ((chart_inv_close F hF true).mp hc)
  intro hc
  have hc' := (chart_inv_close F hF true (u:=w) (v:=shift F b)).mpr hc
  change closeSq (4^9) a (mirror true (inverseShift F (shift F b))) at hc'
  rw [inverseShift_shift_general F _ hF.1] at hc'
  exact opposite_halfspace_no_close (by decide) haF hbF' haN hbN' haSide hbSide hClear hc'

end HyperbolicBugma.FermiIncidentModuleClear

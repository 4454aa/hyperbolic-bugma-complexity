import FermiGridSeparation

namespace HyperbolicBugma.FermiGridSides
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

theorem reverse_route_exact {a b : Vec} {xs : List Vec} (h : Route originalEdge a b xs) :
    Route originalEdge b a xs.reverse := by
  induction h with
  | single a=>exact Route.single a
  | @cons a c b xs he hr ih=>
    have hTail:=Route.cons (edge_symm he) (Route.single a)
    have hSplice := (HyperbolicBugma.AnnulusStageList.splice_route ih hTail).1
    have hs (zz : List Vec) : HyperbolicBugma.AnnulusStageList.splice (zz++[c]) [c,a]=zz++[c,a] := by
      induction zz with
      | nil=>rfl
      | cons d zz ih=>
        cases zz with
        | nil=>rfl
        | cons e zz=>simp only [List.cons_append,HyperbolicBugma.AnnulusStageList.splice] at ih ⊢; rw [ih]
    have hhead : ∃ tail,xs=c::tail := by cases hr <;> exact ⟨_,rfl⟩
    obtain ⟨tail,rfl⟩:=hhead
    rw [List.reverse_cons,hs] at hSplice
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using hSplice

theorem ray_x_pos {n : Nat} (hn : 0<n) : (eastCenter n).x.positive=true := by
  rw [cardinal_ray_vec]
  obtain ⟨m,rfl⟩ : ∃ m,n=m+1 := ⟨n-1,by omega⟩
  change ((axis m).c.add (phi.mul (axis m).s)).positive=true
  exact positive_add_weak (axis m).cpos (nn_mul (Or.inr (by decide : phi.positive=true)) (axis_nonneg_s m))

theorem ray_pos_from_exterior {A : Int} {n : Nat} (hA : 1≤A)
    (hfar : ¬closeSq A unitK (eastCenter n)) : (eastCenter n).x.positive=true := by
  apply ray_x_pos
  by_cases hn : n=0
  · subst n
    exact False.elim (hfar (close_mono unitK_future unitK_future (by decide) hA (close_self _)))
  · omega

theorem horizontal_left_side {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) :
    ∀ u∈H.cells,(chartInv (southFrame (S.row j)) false u).x.positive=true := by
  let F:=southFrame (S.row j)
  have hF:=south_frame_valid (S.row j)
  apply mapped_route_halfspace F hF false (L:=4^9) (by decide) H.route
  · change (chartInv F false (chartMap F false (eastCenter H.east))).x.positive=true
    rw [chart_inv_map_same F hF false]
    exact ray_pos_from_exterior (by have :=S.hT; have :=S.hRT; omega) H.eFar
  · intro u hu
    refine ⟨(H.cellActual u hu).1,(H.cellActual u hu).2,?_⟩
    exact fun z hz hx=>H.cellAxes u hu z hz (Or.inl hx)

theorem horizontal_right_side {S : GridScale} {j : Nat} (H : HorizontalTemplate S j) :
    ∀ u∈H.cells,(chartInv (rightFrame (S.row j)) true u).x.positive=true := by
  let F:=rightFrame (S.row j)
  have hF:=right_frame_valid (S.row j)
  have hRev:=reverse_route_exact H.route
  have h:=mapped_route_halfspace F hF true (L:=4^9) (by decide) hRev (by
    rw [chart_inv_map_same F hF true]
    exact ray_pos_from_exterior (by have :=S.hT; have :=S.hRT; omega) H.wFar)
    (by intro u hu
        have hu':=List.mem_reverse.mp hu
        exact ⟨(H.cellActual u hu').1,(H.cellActual u hu').2,
          fun z hz hx=>H.cellAxes u hu' z hz (Or.inr hx)⟩)
  exact fun u hu=>h u (List.mem_reverse.mpr hu)

theorem chart_inv_right_translate (j : Nat) (v : Vec) :
    chartInv (rightFrame j) true (xTranslate 1 v)=mirror true (chartInv (southFrame j) false v) := by
  let F:=southFrame j
  have hF:=south_frame_valid j
  have h1:=right_frame_valid j
  have he : shift (rightFrame j) (inverseShift F v)=xTranslate 1 v := by
    unfold rightFrame
    rw [←shift_compose,inverseShift_right F _ hF.1,east_frame_action_all]
  rw [←he]
  unfold chartInv
  rw [inverseShift_shift_general _ _ h1.1]
  rfl

theorem xTranslate_add (i q : Nat) (v : Vec) : xTranslate (i+q) v=xTranslate i (xTranslate q v) := by
  rw [←east_frame_action_all,←east_frame_action_all,←east_frame_action_all,east_frame_add,←shift_compose]

/-- Adjacent horizontal edges at a shared macro vertex are on opposite
    sides of its vertical axis, and are therefore separated despite
    sharing the same row and incident macro vertex. -/
theorem horizontal_neighbor_clear {S : GridScale} {i j : Nat}
    (H G : HorizontalTemplate S j) {w z : Vec} (hw : w∈H.cells) (hz : z∈G.cells) :
    ¬closeSq (4^9) (xTranslate i w) (xTranslate (i+1) z) := by
  rw [xTranslate_add]
  intro hc
  have h:= (translate_close i).mp hc
  let F:=rightFrame (S.row j)
  have hF:=right_frame_valid (S.row j)
  let a:=chartInv F true w
  let b:=chartInv F true (xTranslate 1 z)
  have hA : Future a:=chart_inv_future F hF true (H.cellActual w hw).1
  have hB : Future b:=chart_inv_future F hF true (translate_future 1 (G.cellActual z hz).1)
  have hnA : dot a a=Phi.one := by unfold a; rw [chart_inv_dot F hF]; exact (H.cellActual w hw).2
  have hnB : dot b b=Phi.one := by unfold b; rw [chart_inv_dot F hF,translate_dot]; exact (G.cellActual z hz).2
  have hPos : NN a.x := Or.inr (horizontal_right_side H w hw)
  have hNeg : NN (pneg b.x) := by
    unfold b F
    rw [chart_inv_right_translate]
    change NN (pneg (pneg (chartInv (southFrame (S.row j)) false z).x))
    have he : pneg (pneg (chartInv (southFrame (S.row j)) false z).x)=(chartInv (southFrame (S.row j)) false z).x := by
      unfold pneg; apply phi_ext <;> simp [Phi.sub,Phi.zero] <;> omega
    rw [he]
    exact Or.inr (horizontal_left_side G z hz)
  have hClear : ∀ v,Future v→v.x=Phi.zero→¬closeSq (4^9) a v := by
    intro v hv hx hclose
    let u:=chartMap F true v
    have hu:=chart_map_future F hF true hv
    have haxis : (inverseShift F u).x=Phi.zero := by
      unfold u chartMap
      rw [inverseShift_shift_general _ _ hF.1]
      exact mirror_x_axis true hx
    have he : chartInv F true u=v := chart_inv_map_same F hF true v
    rw [←he] at hclose
    exact H.cellAxes w hw u hu (Or.inr haxis) ((chart_inv_close F hF true).mp hclose)
  exact opposite_halfspace_no_close (by decide) hA hB hnA hnB hPos hNeg hClear ((chart_inv_close F hF true).mpr h)

end HyperbolicBugma.FermiGridSides

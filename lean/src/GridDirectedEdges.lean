import FermiGridFamily
import MacroWireRoute

namespace HyperbolicBugma.GridDirectedEdges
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


open HyperbolicBugma.FermiIncidentModuleClear
open HyperbolicBugma.CutDecomposedArms HyperbolicBugma.CutoffLarge
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.OldPrefixRadiusBound


open HyperbolicBugma.FermiDeviceTemplates


open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.FermiGridEdgeGap HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiStrongGridHorizontal


open HyperbolicBugma.FermiGridFamily HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiGridSides (reverse_route_exact)

def dirOf (p q : Point) : Fin 4 :=
  if q.1=p.1+1 then 0 else if q.2=p.2+1 then 1 else if p.1=q.1+1 then 2 else 3

def reverseDir (d : Fin 4) : Fin 4 := ⟨(d.val+2)%4,by omega⟩

theorem reverseDir_twice (d : Fin 4) : reverseDir (reverseDir d)=d := by
  apply Fin.ext
  change ((d.val+2)%4+2)%4=d.val
  omega

theorem dirOf_reverse {p q : Point} (h : GridEdge p q) : dirOf q p=reverseDir (dirOf p q) := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,r⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simp [dirOf,reverseDir,show ¬i=i+1+1 by omega]
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    simp [dirOf,reverseDir,show ¬k=k+1+1 by omega]
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simp [dirOf,reverseDir,show ¬j=j+1+1 by omega]
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    simp [dirOf,reverseDir,show ¬r=r+1+1 by omega]; apply Fin.ext; change (1:Nat)=(3+2)%4; decide

def linkedCells {S : GridScale} (G : GridFamily S) (p q : Point) : List Vec :=
  if q.1=p.1+1 then horizontalCells G p
  else if q.2=p.2+1 then verticalCells G p
  else if p.1=q.1+1 then (horizontalCells G q).reverse
  else (verticalCells G q).reverse

theorem linked_route {S : GridScale} (G : GridFamily S) {p q : Point} (h : GridEdge p q) :
    Route originalEdge (socketCell G p (dirOf p q)) (socketCell G q (reverseDir (dirOf p q))) (linkedCells G p q) := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,r⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simpa [dirOf,linkedCells,reverseDir] using horizontal_grid_route G i j
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    have h:=reverse_route_exact (horizontal_grid_route G k r)
    simpa [dirOf,linkedCells,reverseDir,show ¬k=k+1+1 by omega] using h
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simpa [dirOf,linkedCells,reverseDir] using vertical_grid_route G i j
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    have h:=reverse_route_exact (vertical_grid_route G k r)
    simpa [dirOf,linkedCells,reverseDir,show ¬r=r+1+1 by omega] using h

def pairs {A : Type} : List A→List (A×A)
  | []=>[]
  | [_]=>[]
  | a::b::xs=>(a,b)::pairs (b::xs)

theorem pair_route_edge {A : Type} {E : A→A→Prop} {a b : A} {xs : List A} (h : Route E a b xs)
    {p : A×A} (hp : p∈pairs xs) : E p.1 p.2 := by
  induction h with
  | single a=>simp [pairs] at hp
  | @cons a c b xs he hr ih=>
    have hh : ∃ tail,xs=c::tail := by cases hr <;> exact ⟨_,rfl⟩
    obtain ⟨tail,rfl⟩:=hh
    simp only [pairs,List.mem_cons] at hp
    rcases hp with rfl|h
    · exact he
    · exact ih h

theorem pair_mem_endpoints {A : Type} {xs : List A} {p : A×A} (hp : p∈pairs xs) :
    p.1∈xs ∧ p.2∈xs := by
  induction xs with
  | nil=>simp [pairs] at hp
  | cons a xs ih=>
    cases xs with
    | nil=>simp [pairs] at hp
    | cons b xs=>
      simp only [pairs,List.mem_cons] at hp
      rcases hp with rfl|h
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

end HyperbolicBugma.GridDirectedEdges

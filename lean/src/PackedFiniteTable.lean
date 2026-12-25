import PackedTemplateBounds
import PackedOutputBound
namespace HyperbolicBugma.PackedReduction
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.PackedWireList HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.PackedStripSize HyperbolicBugma.PackedTemplateBounds
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.Periodic
open HyperbolicBugma.FermiMacroFrames HyperbolicBugma.CoefficientBound
open HyperbolicBugma.ReductionEncoding HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiStrongGridHorizontal
open HyperbolicBugma.FermiAxisNearest HyperbolicBugma.NativePrefixFrames HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.GramInverse HyperbolicBugma.FullAtlasGeometry
set_option maxHeartbeats 150000
set_option maxRecDepth 3000

/-- A fixed finite row table replaces all geometric choices during compilation
    of input-dependent sites and edges. Only the bandwidth fixes its size. -/
structure RowData where
  lock : List Frame
  cross : List Frame
  horizontal : List Frame
  vertical : List Frame
  spoke : Fin 4→List Frame
deriving Inhabited
attribute [local irreducible] armLocal widen

noncomputable def rowData {S:GridScale} (G:GridFamily S) (j:Nat):RowData :=
  ⟨armLocal G (0,j) .lock [],armLocal G (0,j) .cross [],
    widen (G.horiz j).cells,widen (verticalCells G (0,j)),
    fun d=>widen (emptySpoke (G.horiz j) d)⟩

noncomputable def constantTable {S:GridScale} (G:GridFamily S) (w:Nat):Array RowData :=
  Array.ofFn (fun j:Fin (rowMax w+1)=>rowData G j.val)

theorem table_row {S:GridScale} (G:GridFamily S) {w j:Nat} (hj:j≤rowMax w):
    (constantTable G w)[j]! = rowData G j:=by
  have H:j<(constantTable G w).size:=by simp [constantTable];omega
  rw [getElem!_pos (constantTable G w) j H]
  simp [constantTable]

def armTable (T:Array RowData) (p:Point) (r:SiteRole) (ds:List (Fin 4)):List Frame:=
  match r with
  | .lock=>T[p.2]!.lock
  | .cross=>T[p.2]!.cross
  | .plain=>ds.flatMap T[p.2]!.spoke

def edgeTable (T:Array RowData) (p q:Point):List Frame:=
  if q.1=p.1+1 then T[p.2]!.horizontal.map (compose (eastFrame p.1))
  else if q.2=p.2+1 then T[p.2]!.vertical.map (compose (eastFrame p.1))
  else if p.1=q.1+1 then T[q.2]!.horizontal.map (compose (eastFrame q.1))
  else T[q.2]!.vertical.map (compose (eastFrame q.1))

theorem arm_table_correct {S:GridScale} (G:GridFamily S) {w:Nat} {p:Point}
    (hp:p.2≤rowMax w) (r:SiteRole) (ds:List (Fin 4)):
    armTable (constantTable G w) p r ds=armLocal G p r ds:=by
  cases r <;> simp [armTable,table_row G hp,rowData,armLocal]
  exact (widen_flatMap ds (emptySpoke (G.horiz p.2))).symm

theorem edge_table_correct {S:GridScale} (G:GridFamily S) {w:Nat} {p q:Point}
    (hp:p.2≤rowMax w) (hq:q.2≤rowMax w):
    edgeTable (constantTable G w) p q=edgeLocal G p q:=by
  simp [edgeTable,edgeLocal,table_row G hp,table_row G hq,rowData]

def packedFromTable (S:GridScale) (T:Array RowData) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w):Array Frame:=
  priorityAtlas (nativeBase S hI B) (prefixExtras S hI B ++
    ((sites hI B).map fun p=>install S p (armTable T p (siteRole hI B p) (activeSides hI B p))) ++
    ((allEdges hI B).map fun e=>edgeTable T e.src e.dst))

theorem packed_table_correct {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat}
    (hI:Valid I) (B:Bandwidth I w):
    packedFromTable S (constantTable G w) hI B=packedAtlas G hI B:=by
  unfold packedFromTable packedAtlas armExtras edgeExtras
  have ha:((sites hI B).map fun p=>install S p (armTable (constantTable G w) p (siteRole hI B p) (activeSides hI B p)))=
    ((sites hI B).map fun p=>install S p (armLocal G p (siteRole hI B p) (activeSides hI B p))):=by
    apply List.map_congr_left
    intro p hp
    rw [arm_table_correct G (packed_site_coords hI B hp).2]
  have he:((allEdges hI B).map fun e=>edgeTable (constantTable G w) e.src e.dst)=
    ((allEdges hI B).map fun e=>edgeLocal G e.src e.dst):=by
    apply List.map_congr_left
    intro e he
    have H:=all_edges_at_sites hI B he
    rw [edge_table_correct G (packed_site_coords hI B (unique_mem.mpr H.1)).2 (packed_site_coords hI B (unique_mem.mpr H.2)).2]
  rw [ha,he]

#print axioms packed_table_correct
end HyperbolicBugma.PackedReduction

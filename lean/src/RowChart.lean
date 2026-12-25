import ChartMove
import AtlasReindex
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic

theorem findIdx_chart (A : ChartMove) (xs : List Vec) (x : Vec) :
    ((xs.map A.pt).findIdx? fun y=>y==A.pt x)=xs.findIdx? (fun y=>y==x) := by
  rw [List.findIdx?_map]
  congr 1
  funext y
  by_cases h : y=x
  · simp [Function.comp_def,h]
  · have h' : A.pt y≠A.pt x := fun hh=>h (A.inj _ _ hh)
    have hb : (y==x)=false := by simpa using h
    have hb' : (A.pt y==A.pt x)=false := by simpa using h'
    simp [Function.comp_def,hb,hb']

def rowChartMatch (A : ChartMove) (f : Nat→Nat) (a b : Row) : Prop :=
  b.center=A.pt a.center ∧ b.adjacent=a.adjacent.map A.pt ∧
  b.links=a.links.map (Option.map f) ∧ b.orient=a.orient

theorem fastRow_chart {A : ChartMove} {F : Frame} {fs ts : Array Frame} {ix jx : Index} {i j : Nat} {f : Nat→Nat}
    (hq : ∀ q∈neighborsOf F, jx.get? (A.pt q)=(ix.get? q).map f)
    (hh : ∀ q∈neighborsOf F,∀ k,ix.get? q=some k → ts[f k]! = A.frm fs[k]!) :
    rowChartMatch A f (fastRow fs ix i F) (fastRow ts jx j (A.frm F)) := by
  have hl : (neighborsOf (A.frm F)).map (fun q=>jx.get? q) =
      ((neighborsOf F).map (fun q=>ix.get? q)).map (Option.map f) := by
    rw [A.neighbors,List.map_map,List.map_map]
    apply List.map_congr_left
    exact fun q hm=>hq q hm
  refine ⟨A.center F,A.neighbors F,hl,?_⟩
  unfold fastRow
  simp only [hl]
  apply List.map_congr_left
  intro d hd
  have hdl : d<4 := List.mem_range.mp hd
  have hn : d<(neighborsOf F).length := by simpa [neighborsOf] using hdl
  have hmap : ((neighborsOf F).map (fun q=>ix.get? q))[d]! = ix.get? (neighborsOf F)[d]! := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hn]
  have hmap' : (((neighborsOf F).map (fun q=>ix.get? q)).map (Option.map f))[d]! =
      (ix.get? (neighborsOf F)[d]!).map f := by
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hn]
  rw [hmap,hmap']
  cases hk : ix.get? (neighborsOf F)[d]! with
  | none => rfl
  | some k =>
    have hm : (neighborsOf F)[d]!∈neighborsOf F := by
      rw [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem hn]
      exact List.getElem_mem hn
    have hh' := hh _ hm k hk
    simp only [Option.map,hh',A.neighbors,A.center]
    change (((((neighborsOf fs[k]!).map A.pt).findIdx? (fun v=>v==A.pt F.c0)).getD 0)+6-d)%4 = _
    rw [findIdx_chart]

def pFrames (n : Nat) := (periodicFrames n).toArray

def windowIndex (kind : WindowKind) (n : Nat) : Nat→Nat :=
  reindex (pFrames 4) (pFrames n) (kind.chart n).pt

theorem pFrames_nodup (n : Nat) : ((pFrames n).toList.map Frame.c0).Nodup := by
  simp [pFrames,periodic_centers,map_nodup]

theorem windowIndex_injective (kind : WindowKind) (n : Nat) :
    ∀ i j,windowIndex kind n i=windowIndex kind n j→i=j :=
  reindex_injective (pFrames_nodup 4) (kind.chart n).inj

theorem window_index_query {kind : WindowKind} {n : Nat} (hg : kind.good n) {x : Vec}
    (hx : kind.query x) : (periodicAtlas n).index.get? ((kind.chart n).pt x)=
    ((periodicAtlas 4).index.get? x).map (windowIndex kind n) := by
  apply reindex_query
  simpa [pFrames,periodic_centers] using WindowKind.mem_iff hg hx

theorem window_index_frame {kind : WindowKind} {n : Nat} (hg : kind.good n) {i : Nat}
    (hi : i<(pFrames 4).size) (hx : kind.query (pFrames 4)[i]!.c0) :
    windowIndex kind n i<(pFrames n).size ∧ (pFrames n)[windowIndex kind n i]! =
      (kind.chart n).frm (pFrames 4)[i]! := by
  apply reindex_frame (pFrames_nodup n) hi ((kind.chart n).center _)
  have hm : (pFrames 4)[i]! ∈ periodicFrames 4 := by
    rw [getElem!_pos (pFrames 4) i hi]
    have hb : (pFrames 4)[i]∈(pFrames 4).toList := Array.mem_toList.mpr (Array.getElem_mem hi)
    simpa [pFrames] using hb
  simpa [pFrames] using WindowKind.frame_mem hg hm hx

/-- A complete row is mapped by the exact periodic window chart whenever
all five center/neighbor addresses have a valid window classification. -/
theorem window_row_match {kind : WindowKind} {n : Nat} (hg : kind.good n) {i : Nat}
    (hi : i<(pFrames 4).size) (hc : kind.query (pFrames 4)[i]!.c0)
    (hn : ∀ q∈neighborsOf (pFrames 4)[i]!,kind.query q) :
    rowChartMatch (kind.chart n) (windowIndex kind n)
      (periodicAtlas 4).rows[i]! (periodicAtlas n).rows[windowIndex kind n i]! := by
  have he := window_index_frame hg hi hc
  change rowChartMatch (kind.chart n) (windowIndex kind n)
    (fromFrames (pFrames 4)).rows[i]! (fromFrames (pFrames n)).rows[windowIndex kind n i]!
  rw [fastRow_at _ _ hi,fastRow_at _ _ he.1,he.2]
  apply fastRow_chart
  · intro q hq
    exact window_index_query hg (hn q hq)
  · intro q hq k hk
    have hh:=indexed_center (fs:=pFrames 4) hk
    have hq' : kind.query (pFrames 4)[k]!.c0 := by rw [hh.2.1]; exact hn q hq
    exact (window_index_frame hg hh.1 hq').2

end HyperbolicBugma.GlobalGeometry

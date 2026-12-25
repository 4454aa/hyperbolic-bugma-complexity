import RowChart
import TransportFrame
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic

abbrev refAtlas : Atlas := periodicAtlas 4

theorem row_center_eq (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]!.center=fs[i]!.c0 := by rw [fastRow_at fs i hi]; rfl

theorem row_neighbors_eq (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]!.adjacent=neighborsOf fs[i]! := by rw [fastRow_at fs i hi]; rfl

theorem row_links_eq (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]!.links=((fromFrames fs).rows[i]!.adjacent.map ((fromFrames fs).index.get?)) := by
  rw [fastRow_at fs i hi]; rfl

theorem row_adj_len (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]!.adjacent.length=4 := by rw [row_neighbors_eq fs i hi]; rfl

theorem row_links_len (fs : Array Frame) (i : Nat) (hi : i<fs.size) :
    (fromFrames fs).rows[i]!.links.length=4 := by rw [row_links_eq fs i hi,List.length_map,row_adj_len fs i hi]

theorem list_map_get! {α β : Type} [Inhabited α] [Inhabited β] (xs : List α) (f : α→β) {i : Nat} (hi : i<xs.length) :
    (xs.map f)[i]! = (f xs[i]!) := by
  simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]

theorem row_link_lookup (fs : Array Frame) (i : Nat) (hi : i<fs.size) {d : Nat} (hd : d<4) :
    (fromFrames fs).rows[i]!.links[d]! = (fromFrames fs).index.get? (fromFrames fs).rows[i]!.adjacent[d]! := by
  rw [row_links_eq fs i hi]
  exact list_map_get! _ _ (by rwa [row_adj_len fs i hi])

theorem rowChart_link_at {A : ChartMove} {f : Nat→Nat} {r s : Row}
    (hm : rowChartMatch A f r s) {d : Nat} (hd : d<r.links.length) :
    s.links[d]! = (r.links[d]!).map f := by rw [hm.2.2.1,list_map_get! _ _ hd]

/-- Four precise membership eliminators for the actual query enumeration. -/
theorem query_center (T : Atlas) (p h : Nat) (hh : h<4) :
    T.rows[p]!.center∈queries T (4*p+h) := by
  unfold queries
  rw [show (4*p+h)/4=p by omega]
  simp

theorem query_adjacent (T : Atlas) (p h : Nat) (hh : h<4) {x : Vec}
    (hx : x∈T.rows[p]!.adjacent) : x∈queries T (4*p+h) := by
  unfold queries
  rw [show (4*p+h)/4=p by omega]
  simp [hx]

theorem query_target_adjacent (T : Atlas) (p h : Nat) (hh : h<4) {q : Nat}
    (hq : some q∈T.rows[p]!.links) {x : Vec} (hx : x∈T.rows[q]!.adjacent) :
    x∈queries T (4*p+h) := by
  unfold queries
  rw [show (4*p+h)/4=p by omega]
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_append,List.mem_flatMap]
  exact Or.inr (Or.inl (Or.inr ⟨some q,hq,hx⟩))

theorem query_contact (T : Atlas) (p h : Nat) (hh : h<4) {d : Nat} (hd : d∈([1,3]:List Nat))
    {e : CanonicalEvent} (he : e∈events1) :
    baseTransform T.rows[p]! ((h+d)%4) h e.center∈queries T (4*p+h) := by
  unfold queries
  rw [show (4*p+h)/4=p by omega,show (4*p+h)%4=h by omega]
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.mem_append,List.mem_flatMap]
  exact Or.inr (Or.inr ⟨d,by simpa using hd,List.mem_map.mpr ⟨e,he,rfl⟩⟩)

/-- The output hypothesis needed by the swept-contact checker is proved
from the same window chart as all other local coordinates. -/
theorem window_baseTransform {kind : WindowKind} {n : Nat} (hg : kind.good n) {p : Nat}
    (hp : p<(pFrames 4).size) (hc : kind.query (pFrames 4)[p]!.c0)
    (d h : Nat) (v : Vec) :
    baseTransform (periodicAtlas n).rows[windowIndex kind n p]! d h v=
      (kind.chart n).pt (baseTransform refAtlas.rows[p]! d h v) := by
  have he:=window_index_frame hg hp hc
  change baseTransform (fromFrames (pFrames n)).rows[windowIndex kind n p]! d h v=
      (kind.chart n).pt (baseTransform (fromFrames (pFrames 4)).rows[p]! d h v)
  rw [fastRow_at _ _ hp,fastRow_at _ _ he.1,he.2]
  exact baseTransform_chart _ _ _ _ _ _ _ _ _ _ _

/-- Axial rules do not consult side-sweep contacts. -/
theorem fastStep_commutes_axis {T U : Atlas} {f : Nat→Nat} {p h d : Nat}
    (hd : d%2≠1)
    (hlinks : ∀ i<4,U.rows[f p]!.links[i]! = (T.rows[p]!.links[i]!).map f)
    (horient : ∀ i<4,U.rows[f p]!.orient[i]! = T.rows[p]!.orient[i]!)
    (htarget : ∀ q, T.rows[p]!.links[(h+d)%4]! = some q →
      ∀ i<4,U.rows[f q]!.links[i]! = (T.rows[q]!.links[i]!).map f)
    (hh : h<4) : fastStep U (f p) h d = (fastStep T p h d).map (mapPose f) := by
  unfold fastStep
  dsimp only
  rw [hlinks ((h+d)%4) (by omega),horient ((h+d)%4) (by omega),hlinks h hh]
  cases hq : T.rows[p]!.links[(h+d)%4]! with
  | none=>rfl
  | some q=>
    simp only [bind,Option.bind,Option.map]
    try dsimp only
    cases ha : T.rows[p]!.links[h]! with
    | none=>rfl
    | some a=>
      simp only [bind,Option.bind,Option.map]
      try dsimp only
      let nh := (h+T.rows[p]!.orient[(h+d)%4]!)%4
      rw [htarget q hq ((h+T.rows[p]!.orient[(h+d)%4]!)%4) (by omega)]
      cases hb : T.rows[q]!.links[(h+T.rows[p]!.orient[(h+d)%4]!)%4]! with
      | none=>rfl
      | some b=>
        simp only [bind,Option.bind,Option.map]
        try dsimp only
        have hp := mapPose_eq f q nh (by unfold nh; omega)
        simp only [hd,if_false]
        change some (4*f q+nh) = some (mapPose f (4*q+nh))
        rw [hp]

/-- Crucial local-to-periodic statement: every actual empty transport input
from a reference pose whose exact queried addresses belong to its window
has precisely the same legal result in every corresponding layer. The
result is an actual cell/heading code of the new periodic atlas. -/
theorem window_fastStep {kind : WindowKind} {n p h d : Nat} (hg : kind.good n)
    (hp : p<(pFrames 4).size) (hh : h<4) (hd : d<4)
    (hquery : ∀ x∈queries refAtlas (4*p+h),kind.query x) :
    fastStep (periodicAtlas n) (windowIndex kind n p) h d =
      (fastStep refAtlas p h d).map (mapPose (windowIndex kind n)) := by
  have hc : kind.query (pFrames 4)[p]!.c0 := by
    rw [← row_center_eq (pFrames 4) p hp]
    exact hquery _ (query_center refAtlas p h hh)
  have hn : ∀ x∈neighborsOf (pFrames 4)[p]!,kind.query x := by
    intro x hx
    rw [← row_neighbors_eq (pFrames 4) p hp] at hx
    exact hquery x (query_adjacent refAtlas p h hh hx)
  have hm := window_row_match hg hp hc hn
  have hlinks : ∀ i<4,(periodicAtlas n).rows[windowIndex kind n p]!.links[i]! = (refAtlas.rows[p]!.links[i]!).map (windowIndex kind n) := by
    intro i hi
    exact rowChart_link_at hm (by change i<(fromFrames (pFrames 4)).rows[p]!.links.length; rw [row_links_len (pFrames 4) p hp]; exact hi)
  have horient : ∀ i<4,(periodicAtlas n).rows[windowIndex kind n p]!.orient[i]! = refAtlas.rows[p]!.orient[i]! := by
    intro i hi; rw [hm.2.2.2]
  have htarget : ∀ q,refAtlas.rows[p]!.links[(h+d)%4]! = some q→
      ∀ i<4,(periodicAtlas n).rows[windowIndex kind n q]!.links[i]! = (refAtlas.rows[q]!.links[i]!).map (windowIndex kind n) := by
    intro q hq i hi
    let port := (h+d)%4
    have hp0 : port<4 := by unfold port; omega
    have he : refAtlas.index.get? refAtlas.rows[p]!.adjacent[port]! = some q := by
      change (fromFrames (pFrames 4)).index.get? (fromFrames (pFrames 4)).rows[p]!.adjacent[port]! = some q
      rw [← row_link_lookup (pFrames 4) p hp hp0]
      exact hq
    have hq0:=indexed_center (fs:=pFrames 4) he
    have hmem : refAtlas.rows[p]!.adjacent[port]!∈refAtlas.rows[p]!.adjacent := by
      have hpa : port<refAtlas.rows[p]!.adjacent.length := by
        change port<(fromFrames (pFrames 4)).rows[p]!.adjacent.length
        rw [row_adj_len (pFrames 4) p hp]; exact hp0
      rw [getElem!_pos refAtlas.rows[p]!.adjacent port hpa]
      exact List.getElem_mem hpa
    have hcq : kind.query (pFrames 4)[q]!.c0 := by
      rw [hq0.2.1]
      exact hquery _ (query_adjacent refAtlas p h hh hmem)
    have hqmem : some q∈refAtlas.rows[p]!.links := by
      have hpl : (h+d)%4<refAtlas.rows[p]!.links.length := by
        change (h+d)%4<(fromFrames (pFrames 4)).rows[p]!.links.length
        rw [row_links_len (pFrames 4) p hp]; omega
      rw [← hq,getElem!_pos refAtlas.rows[p]!.links ((h+d)%4) hpl]
      exact List.getElem_mem hpl
    have hnq : ∀ x∈neighborsOf (pFrames 4)[q]!,kind.query x := by
      intro x hx
      rw [← row_neighbors_eq (pFrames 4) q hq0.1] at hx
      exact hquery x (query_target_adjacent refAtlas p h hh hqmem hx)
    exact rowChart_link_at (window_row_match hg hq0.1 hcq hnq) (by change i<(fromFrames (pFrames 4)).rows[q]!.links.length; rw [row_links_len (pFrames 4) q hq0.1]; exact hi)
  by_cases hs : d%2=1
  · apply fastStep_commutes (windowIndex_injective kind n) hlinks horient htarget _ hh
    intro e he
    rw [window_baseTransform hg hp hc]
    apply window_index_query hg
    have hds : d∈([1,3]:List Nat) := by simp; omega
    exact hquery _ (query_contact refAtlas p h hh hds he)
  · exact fastStep_commutes_axis hs hlinks horient htarget hh

end HyperbolicBugma.GlobalTransport

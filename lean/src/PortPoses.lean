import PortWindow
import WindowTransport
import PeriodicReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic

def portPosePair (n l k : Nat) : Option (Nat×Nat) :=
  posesOf (periodicAtlas n) (portPoint false l k) (portPoint true l k)

theorem posesOf_chart {kind : WindowKind} {n : Nat} (hg : kind.good n) {x y : Vec}
    (hx : kind.query x) :
    posesOf (periodicAtlas n) ((kind.chart n).pt x) ((kind.chart n).pt y)=
      (posesOf refAtlas x y).map (fun (a,b)=>(mapPose (windowIndex kind n) a,mapPose (windowIndex kind n) b)) := by
  unfold posesOf
  rw [window_index_query hg hx]
  cases hi : refAtlas.index.get? x with
  | none=>rfl
  | some i=>
    simp only [bind,Option.bind,Option.map]
    try dsimp only
    have hh := indexed_center (fs:=pFrames 4) hi
    have hq : kind.query (pFrames 4)[i]!.c0 := by rw [hh.2.1]; exact hx
    have hf := window_index_frame hg hh.1 hq
    have hneigh : (periodicAtlas n).rows[windowIndex kind n i]!.adjacent =
        (refAtlas.rows[i]!.adjacent).map (kind.chart n).pt := by
      change (fromFrames (pFrames n)).rows[windowIndex kind n i]!.adjacent=
        (fromFrames (pFrames 4)).rows[i]!.adjacent.map (kind.chart n).pt
      rw [row_neighbors_eq _ _ hf.1,row_neighbors_eq _ _ hh.1,hf.2,(kind.chart n).neighbors]
    rw [hneigh,findIdx_chart]
    cases hh' : refAtlas.rows[i]!.adjacent.findIdx? (fun q=>q==y) with
    | none=>rfl
    | some h=>
      have hb : h<refAtlas.rows[i]!.adjacent.length := (List.findIdx?_eq_some_iff_getElem.mp hh').choose
      change h<(fromFrames (pFrames 4)).rows[i]!.adjacent.length at hb
      rw [row_adj_len _ _ hh.1] at hb
      simp only [bind,Option.bind,Option.map,Pure.pure]
      try dsimp only
      rw [mapPose_eq _ _ _ hb,mapPose_eq _ _ _ (by omega)]

theorem portPose_chart {kind : WindowKind} {n l k : Nat} (hg : kind.good n) (hl : kind.allowedLayer l)
    (hx : kind.query (portPoint false l k)) :
    portPosePair n (kind.layerImage n l) k=
      (portPosePair 4 l k).map (fun (a,b)=>(mapPose (windowIndex kind n) a,mapPose (windowIndex kind n) b)) := by
  unfold portPosePair
  rw [← kind.port_image hl false,← kind.port_image hl true]
  exact posesOf_chart hg hx

/-- The verified reference network has a pose pair for every source port.
This lemma extracts the local success from the actual Option traversal,
not just from a table of declared coordinates. -/
theorem list_mapM_success {α β : Type} {xs : List α} {f : α→Option β} {ys : List β}
    (h : xs.mapM f=some ys) : ∀ x∈xs,∃ y,f x=some y := by
  induction xs generalizing ys with
  | nil=>simp
  | cons x xs ih=>
    rw [List.mapM_cons] at h
    cases he : f x with
    | none=>simp [he] at h
    | some y=>
      cases ht : xs.mapM f with
      | none=>simp [he,ht] at h
      | some zs=>
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨y,he⟩
        · exact ih ht z hz

theorem buildNetwork_pairs {A : Atlas} {T : Network} (h : buildNetwork A=some T) :
    ∀ x∈portCenters.zip portForwards,∃ y,posesOf A x.1 x.2=some y := by
  unfold buildNetwork at h
  cases he : (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf A a b) with
  | none=>simp [he] at h
  | some ys=>
    intro x hx
    have hh := list_mapM_success he x hx
    rcases x with ⟨a,b⟩
    exact hh

theorem port_pair_mem {l k : Nat} (hl : l<4) (hk : k<8) :
    (portPoint false l k,portPoint true l k)∈portCenters.zip portForwards := by
  rw [← port_reference_checked.1,← port_reference_checked.2]
  unfold portsN
  rw [List.zip_map]
  have h : (8*l+k,8*l+k)∈(List.range (8*4)).zip (List.range (8*4)) := by
    have hi : 8*l+k<((List.range (8*4)).zip (List.range (8*4))).length := by simp; omega
    have hm:=List.getElem_mem hi
    rw [List.getElem_zip] at hm
    simpa [List.getElem_range] using hm
  apply List.mem_map.mpr
  refine ⟨(8*l+k,8*l+k),h,?_⟩
  simp only [Prod.map]
  rw [show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega]

theorem reference_port_exists {T : Network} (h : periodicReference=some T) {l k : Nat}
    (hl : l<4) (hk : k<8) : ∃ y,portPosePair 4 l k=some y :=
  buildNetwork_pairs h _ (port_pair_mem hl hk)

/-- Every port in an arbitrary finite chain has an actual (ordinary and
reverse) board pose, with the original geometric forward direction. -/
theorem periodic_port_exists {T : Network} (h : periodicReference=some T) {n l k : Nat}
    (hn : 3≤n) (hl : l<n) (hk : k<8) : ∃ y,portPosePair n l k=some y := by
  by_cases hz : l=0
  · subst l
    obtain ⟨y,hy⟩ := reference_port_exists h (l:=0) (by omega) hk
    have hh : (WindowKind.first).query (portPoint false 0 k) := Or.inl (port_first_zone hk false)
    have he := portPose_chart (kind:=.first) (n:=n) (l:=0) (k:=k) trivial (by simp [WindowKind.allowedLayer]) hh
    rw [show (WindowKind.first).layerImage n 0=0 by rfl,hy] at he
    exact ⟨_,he⟩
  · by_cases he : l+1=n
    · obtain ⟨y,hy⟩ := reference_port_exists h (l:=3) (by omega) hk
      have hh : (WindowKind.last).query (portPoint false 3 k) := by
        change lastQuery (portPoint false 3 k)
        unfold lastQuery
        rw [show 3=2+1 by omega,port_point_inverse]
        exact Or.inr (port_last_zone hk false)
      have hh' := portPose_chart (kind:=.last) (n:=n) (l:=3) (k:=k) trivial (Or.inr rfl) hh
      have hl' : (WindowKind.last).layerImage n 3=l := by simp [WindowKind.layerImage];omega
      rw [hl',hy] at hh'
      exact ⟨_,hh'⟩
    · obtain ⟨y,hy⟩ := reference_port_exists h (l:=1) (by omega) hk
      have hh : (WindowKind.single (l-1)).query (portPoint false 1 k) := port_middle_zone hk false
      have hh' := portPose_chart (kind:=.single (l-1)) (n:=n) (l:=1) (k:=k) (by change l-1≤n-3; omega) rfl hh
      have hl' : (WindowKind.single (l-1)).layerImage n 1=l := by simp [WindowKind.layerImage];omega
      rw [hl',hy] at hh'
      exact ⟨_,hh'⟩

end HyperbolicBugma.GlobalTransport

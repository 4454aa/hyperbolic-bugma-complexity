import PeriodicCutChart
import PeriodicBase
import NetworkPortIndex
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic

theorem periodic_goal {n : Nat} {T : Network} (h : buildPeriodic n=some T) :
    (periodicAtlas n).index.get? goalCells[0]! = some T.goals.1 := by
  obtain ⟨ps,go,ht,hps,hg,hh,rfl⟩:=buildPeriodic_witness h
  exact hg

theorem periodic_special {n : Nat} {T : Network} (h : buildPeriodic n=some T) :
    special T=4*(pFrames n).size := by
  unfold special; rw [periodic_network_atlas h,periodic_rows_size]

theorem link_goal_iff {kind : WindowKind} {n p d : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hg : kind.good n) (hp : p<(pFrames 4).size) (hd : d<4)
    (hc : kind.query (pFrames 4)[p]!.c0) (hn : ∀ x∈neighborsOf (pFrames 4)[p]!,kind.query x) :
    (periodicAtlas n).rows[windowIndex kind n p]!.links[d]! = some U.goals.1 ↔
    refAtlas.rows[p]!.links[d]! = some T.goals.1 := by
  have hf := window_index_frame hg hp hc
  have hm := window_row_match hg hp hc hn
  have hlen : d<refAtlas.rows[p]!.links.length := by
    change d<(fromFrames (pFrames 4)).rows[p]!.links.length
    rw [row_links_len (pFrames 4) p hp]; exact hd
  rw [rowChart_link_at hm hlen]
  let x := refAtlas.rows[p]!.adjacent[d]!
  have hx : kind.query x := by
    apply hn
    rw [← row_neighbors_eq (pFrames 4) p hp]
    have hla : d<refAtlas.rows[p]!.adjacent.length := by
      change d<(fromFrames (pFrames 4)).rows[p]!.adjacent.length
      rw [row_adj_len (pFrames 4) p hp];exact hd
    change refAtlas.rows[p]!.adjacent[d]!∈refAtlas.rows[p]!.adjacent
    rw [getElem!_pos refAtlas.rows[p]!.adjacent d hla]
    exact List.getElem_mem hla
  have hlink : refAtlas.rows[p]!.links[d]! = refAtlas.index.get? x := row_link_lookup (pFrames 4) p hp hd
  rw [hlink,← window_index_query hg hx]
  have h0 := periodic_goal (buildPeriodic_reference hT)
  have h1 := periodic_goal hU
  constructor
  · intro hh
    have hh' := indexed_center (fs:=pFrames n) hh
    have h1' := indexed_center (fs:=pFrames n) h1
    have he : (kind.chart n).pt x=goalCells[0]! := hh'.2.1.symm.trans h1'.2.1
    rw [(goal_window_eq hx).mp he]
    exact h0
  · intro hh
    have hh' := indexed_center (fs:=pFrames 4) hh
    have h0' := indexed_center (fs:=pFrames 4) h0
    have he : x=goalCells[0]! := hh'.2.1.symm.trans h0'.2.1
    rw [(goal_window_eq hx).mpr he]
    exact h1

theorem fastStep_source_target {fs : Array Frame} {p h d v : Nat}
    (hp : p<fs.size) (hs : fastStep (fromFrames fs) p h d=some v) :
    ∃ q, (fromFrames fs).rows[p]!.links[(h+d)%4]! = some q ∧ v/4=q ∧ q<fs.size := by
  unfold fastStep at hs
  dsimp only at hs
  cases hq : (fromFrames fs).rows[p]!.links[(h+d)%4]! with
  | none=>simp only [hq,bind,Option.bind,reduceCtorEq] at hs
  | some q=>
    simp only [hq,bind,Option.bind] at hs
    cases ha : (fromFrames fs).rows[p]!.links[h]! with
    | none=>simp only [ha,Option.bind,reduceCtorEq] at hs
    | some a=>
      simp only [ha,Option.bind] at hs
      cases hb : (fromFrames fs).rows[q]!.links[(h+(fromFrames fs).rows[p]!.orient[(h+d)%4]!)%4]! with
      | none=>simp only [hb,Option.bind,reduceCtorEq] at hs
      | some b=>
        simp only [hb,Option.bind,Pure.pure] at hs
        have hres : 4*q+(h+(fromFrames fs).rows[p]!.orient[(h+d)%4]!)%4=v := by
          split at hs
          · split at hs
            · contradiction
            · exact Option.some.inj hs
          · exact Option.some.inj hs
        have hx := row_link_lookup fs p hp (show (h+d)%4<4 by omega)
        rw [hq] at hx
        have hidx:=indexed_center (fs:=fs) hx.symm
        exact ⟨q,rfl,by omega,hidx.1⟩

def networkMap (kind : WindowKind) (n : Nat) (T U : Network) (u : Nat) : Nat :=
  if u==special T then special U else if u==win T then win U else mapPose (windowIndex kind n) u

theorem networkMap_ordinary {kind : WindowKind} {n : Nat} {T U : Network} {u : Nat}
    (hu : u<special T) : networkMap kind n T U u=mapPose (windowIndex kind n) u := by
  have h1 : u≠special T := by omega
  have h2 : u≠win T := by unfold win;omega
  simp [networkMap,h1,h2]

theorem networkMap_special {kind : WindowKind} {n : Nat} {T U : Network} :
    networkMap kind n T U (special T)=special U := by simp [networkMap]

theorem networkMap_win {kind : WindowKind} {n : Nat} {T U : Network} :
    networkMap kind n T U (win T)=win U := by
  have he : win T≠special T := by unfold win;omega
  simp [networkMap,he]

theorem flatMap_congr_members {α β : Type} (xs : List α) (f g : α→List β)
    (h : ∀ x∈xs,f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rw [List.flatMap_cons,List.flatMap_cons,h x (by simp),ih (fun y hy=>h y (by simp [hy]))]

theorem move_window {kind : WindowKind} {n p h : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hg : kind.good n)
    (hp : p<(pFrames 4).size) (hh : h<4)
    (hqueries : ∀ x∈queries refAtlas (4*p+h),kind.query x) :
    moveChoices (periodicAtlas n) U.goals.1 (windowIndex kind n p) h (win U) =
      (moveChoices refAtlas T.goals.1 p h (win T)).map (fun (d,u)=>(d,networkMap kind n T U u)) := by
  have hc : kind.query (pFrames 4)[p]!.c0 := by
    rw [← row_center_eq (pFrames 4) p hp]
    exact hqueries _ (query_center refAtlas p h hh)
  have hn : ∀ x∈neighborsOf (pFrames 4)[p]!,kind.query x := by
    intro x hx
    rw [← row_neighbors_eq (pFrames 4) p hp] at hx
    exact hqueries x (query_adjacent refAtlas p h hh hx)
  unfold moveChoices
  rw [List.map_flatMap]
  apply flatMap_congr_members
  intro d hd
  have hd4:=List.mem_range.mp hd
  have hgoal := link_goal_iff hT hU hg hp (show (h+d)%4<4 by omega) hc hn
  have hb : ((periodicAtlas n).rows[windowIndex kind n p]!.links[(h+d)%4]! == some U.goals.1) =
      (refAtlas.rows[p]!.links[(h+d)%4]! == some T.goals.1) := by
    cases h0 : (refAtlas.rows[p]!.links[(h+d)%4]! == some T.goals.1) <;>
      cases h1 : ((periodicAtlas n).rows[windowIndex kind n p]!.links[(h+d)%4]! == some U.goals.1) <;>
      simp_all [beq_iff_eq]
  rw [window_fastStep hg hp hh hd4 hqueries,hb,List.map_append]
  cases hs : fastStep refAtlas p h d with
  | none=>
    simp only [Option.map_none,Option.toList_none,List.nil_append,List.map_nil]
    split <;> simp [networkMap_win]
  | some v=>
    have hsp := fastStep_source_target (fs:=pFrames 4) hp hs
    obtain ⟨q,hq,he,hq'⟩:=hsp
    have hv : v<special T := by
      rw [periodic_special (buildPeriodic_reference hT)];omega
    simp only [Option.map,Option.toList,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
    simp only [networkMap_ordinary hv]
    split <;> simp [networkMap_win]

end HyperbolicBugma.GlobalTransport

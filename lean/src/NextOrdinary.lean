import NextChart
import MoveMembers
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem mapped_eq_root {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hg : kind.good n)
    {u v : Nat} (hu : u<special T) (hx : kind.query (pFrames 4)[u/4]!.c0)
    (hv : v=win T ∨ v<special T) :
    networkMap kind n T U v=networkMap kind n T U u ↔ v=u := by
  rcases hv with rfl|hv
  · have hm := mapped_pose_lt hT hU hg hu hx
    rw [networkMap_win]
    have hne : win U≠networkMap kind n T U u := by unfold win;omega
    have hne' : win T≠u := by unfold win;omega
    simp [hne,hne']
  · rw [networkMap_ordinary hu,networkMap_ordinary hv]
    exact ⟨mapPose_inj (windowIndex_injective kind n) _ _,fun h=>congrArg _ h⟩

theorem filter_map_neq {xs : List Nat} {f : Nat→Nat} {u : Nat}
    (h : ∀ v∈xs,(f v=f u ↔ v=u)) :
    ((xs.map f).filter (fun v=>v != f u)) = (xs.filter (fun v=>v != u)).map f := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have he:=h a (by simp)
    have ht:=ih (fun v hv=>h v (by simp [hv]))
    by_cases ha : a=u
    · have hh:=he.mpr ha
      simp [ha,hh,ht]
    · have hh : f a≠f u := fun h=>ha (he.mp h)
      simp [ha,hh,bne,BEq.beq]
      simpa [bne,BEq.beq] using ht

theorem next_ordinary_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    {u : Nat} (hu : u<special T) (hc : T.cut[u/4]!.isSome=false)
    (hq : ∀ x∈queries refAtlas u,kind.query x) :
    next U (2*(8*(kind.layerImage n l)+k)+r) (networkMap kind n T U u) =
      (next T (2*(8*l+k)+r) u).map (networkMap kind n T U) := by
  let root:=T.ports[2*(8*l+k)+r]!
  have hroot := normal_root_query hT hl hk hr ha
  have hparts:=ordinary_pose_parts (buildPeriodic_reference hT) hu
  have he : 4*(u/4)+u%4=u := by omega
  have hx : kind.query (pFrames 4)[u/4]!.c0 := by
    rw [← row_center_eq (pFrames 4) (u/4) hparts.1]
    have hm:=query_center refAtlas (u/4) (u%4) hparts.2
    rw [he] at hm
    exact hq _ hm
  have hb:=mapped_pose_lt hT hU hg hu hx
  have hcut:=periodic_cut_chart hT hU hn hg hparts.1 hx
  have hm : (networkMap kind n T U u)/4=windowIndex kind n (u/4) := by rw [networkMap_ordinary hu];unfold mapPose;omega
  have hc' : U.cut[(networkMap kind n T U u)/4]!.isSome=false := by rw [hm,hcut,hc]
  have hne : u≠special T := by omega
  have hne' : networkMap kind n T U u≠special U := by omega
  unfold next
  simp only [beq_iff_eq,hne,hne',if_false,Nat.not_le.mpr hu,Nat.not_le.mpr hb,
      decide_false,Bool.false_or,hc,hc',Bool.false_eq_true]
  rw [base_window hT hU hg hu hq,networkMap_port hT hU hn hg hl hk hr ha,List.map_map]
  have hcomp : (Prod.snd ∘ (fun (x : Nat×Nat)=>(x.1,networkMap kind n T U x.2))) = networkMap kind n T U ∘ Prod.snd := by rfl
  change List.filter _ (List.map (networkMap kind n T U ∘ Prod.snd) T.base[u]!) = _
  rw [← List.map_map]
  change (((T.base[u]!.map Prod.snd).map (networkMap kind n T U)).filter
    (fun v=>v != networkMap kind n T U root)) = _
  apply filter_map_neq
  intro v hv
  obtain ⟨⟨d,b⟩,hb,he⟩:=List.mem_map.mp hv
  dsimp only at he
  subst b
  have hmem:=move_member_window hT hu hq hb
  exact mapped_eq_root hT hU hg hroot.1 hroot.2 (hmem.imp id And.left)

end HyperbolicBugma.GlobalTransport

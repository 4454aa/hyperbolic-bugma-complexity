import RootChartData
import NextOrdinary
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem root_next_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    {u : Nat} (h : RootChartReady kind T (2*(8*l+k)+r) u) :
    next U (2*(8*(kind.layerImage n l)+k)+r) (networkMap kind n T U u) =
      (next T (2*(8*l+k)+r) u).map (networkMap kind n T U) := by
  unfold RootChartReady at h
  split at h
  · rename_i he
    subst u
    exact next_special_chart hT hU hn hg hl hk hr ha h
  · split at h
    · rename_i he
      subst u
      exact next_win_chart _ _
    · obtain ⟨hu,hx,hq⟩:=h
      cases hc : T.cut[u/4]!.isSome
      · exact next_ordinary_chart hT hU hn hg hl hk hr ha hu hc (hq hc)
      · exact next_cut_chart hT hU hn hg hu hx hc _ _

theorem root_ready_map_inj {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hg : kind.good n)
    {r u v : Nat} (hu : RootChartReady kind T r u)
    (hv : v=special T ∨ v=win T ∨ (v<special T ∧ kind.query (pFrames 4)[v/4]!.c0))
    (he : networkMap kind n T U u=networkMap kind n T U v) : u=v := by
  have hU0 : special U≠win U := by unfold win;omega
  have hu' : u=special T ∨ u=win T ∨ (u<special T ∧ kind.query (pFrames 4)[u/4]!.c0) := by
    unfold RootChartReady at hu
    split at hu
    · exact Or.inl (by assumption)
    · split at hu
      · exact Or.inr (Or.inl (by assumption))
      · exact Or.inr (Or.inr ⟨hu.1,hu.2.1⟩)
  rcases hu' with rfl|rfl|⟨hus,hux⟩ <;> rcases hv with rfl|rfl|⟨hvs,hvx⟩
  · rfl
  · rw [networkMap_special,networkMap_win] at he
    contradiction
  · rw [networkMap_special] at he
    have hh:=mapped_pose_lt hT hU hg hvs hvx
    omega
  · rw [networkMap_win,networkMap_special] at he
    exact False.elim (hU0 he.symm)
  · rfl
  · rw [networkMap_win] at he
    have hh:=mapped_pose_lt hT hU hg hvs hvx
    unfold win at he
    omega
  · rw [networkMap_special] at he
    have hh:=mapped_pose_lt hT hU hg hus hux
    omega
  · rw [networkMap_win] at he
    have hh:=mapped_pose_lt hT hU hg hus hux
    unfold win at he
    omega
  · rw [networkMap_ordinary hus,networkMap_ordinary hvs] at he
    exact mapPose_inj (windowIndex_injective kind n) _ _ he

theorem periodic_walk_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    {ls : Table} (hc : check ls (special T) (next T (2*(8*l+k)+r))=true)
    (hready : ∀ u,present ls u=true→RootChartReady kind T (2*(8*l+k)+r) u)
    {v : Nat} (hv : v=special T ∨ v=win T ∨ (v<special T ∧ kind.query (pFrames 4)[v/4]!.c0)) :
    ∀ k',FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (special U) (networkMap kind n T U v) k'
      ↔ FastDistances.Walk (next T (2*(8*l+k)+r)) (special T) v k' := by
  let f:=networkMap kind n T U
  have hm := fun u h=>root_next_chart hT hU hn hg hl hk hr ha (hready u h)
  have hclosed:=checked_present_closed hc
  have hroot:=checked_present_root hc
  intro k'
  constructor
  · intro w
    have w' : FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (f (special T)) (f v) k' := by simpa only [f,networkMap_special] using w
    obtain ⟨a,ha',he,wa⟩:=walk_chart_reflect hclosed hm hroot w'
    have he':=root_ready_map_inj hT hU hg (hready _ ha') hv he
    simpa [he'] using wa
  · intro w
    have wa:=(walk_chart_forward hclosed hm hroot w).2
    simpa only [networkMap_special] using wa

end HyperbolicBugma.GlobalTransport

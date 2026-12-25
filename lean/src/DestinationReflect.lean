import RootChart
import RootRepresentatives
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem target_port_reflect {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n) {l k r u : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (hu : u<special T) (hx : kind.query (pFrames 4)[u/4]!.c0)
    (he : networkMap kind n T U u=U.ports[2*(8*l+k)+r]!) :
    ∃ a,a<4 ∧ kind.allowedLayer a ∧ kind.layerImage n a=l ∧ u=T.ports[2*(8*a+k)+r]! := by
  have hu' := ordinary_pose_parts (buildPeriodic_reference hT) hu
  have hf:=window_index_frame hg hu'.1 hx
  have hh:=periodic_port_slot' hT hU hn hl hk hr
  have hi : windowIndex kind n (u/4)=U.ports[2*(8*l+k)+r]!/4 := by
    rw [networkMap_ordinary hu] at he
    unfold mapPose at he
    omega
  rw [← hi,hf.2,(kind.chart n).center] at hh
  obtain ⟨a,ha,haa,hl',he'⟩:=WindowKind.port_reflect hl hk hx hh.2
  have hmap:=networkMap_port hT hU hn hg ha hk hr haa
  rw [hl',← he] at hmap
  have hslot:=normal_root_query hT ha hk hr haa
  rw [networkMap_ordinary hu,networkMap_ordinary hslot.1] at hmap
  exact ⟨a,ha,haa,hl',mapPose_inj (windowIndex_injective kind n) _ _ hmap⟩

theorem root_chart_reachable_reflect {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U) (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    {ls : Table} (hc : check ls (special T) (next T (2*(8*l+k)+r))=true)
    (hready : ∀ u,present ls u=true→RootChartReady kind T (2*(8*l+k)+r) u)
    {l' k' r' d : Nat} (hl' : l'<n) (hk' : k'<8) (hr' : r'<2)
    (w : FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (special U)
      U.ports[2*(8*l'+k')+r']! d) :
    ∃ a,a<4 ∧ kind.allowedLayer a ∧ kind.layerImage n a=l' ∧
    FastDistances.Walk (next T (2*(8*l+k)+r)) (special T) T.ports[2*(8*a+k')+r']! d := by
  let f:=networkMap kind n T U
  have hm := fun u h=>root_next_chart hT hU hn hg hl hk hr ha (hready u h)
  have hclosed:=checked_present_closed hc
  have hroot:=checked_present_root hc
  have w' : FastDistances.Walk (next U (2*(8*(kind.layerImage n l)+k)+r)) (f (special T))
      U.ports[2*(8*l'+k')+r']! d := by simpa only [f,networkMap_special] using w
  obtain ⟨u,hu,he,wu⟩:=walk_chart_reflect hclosed hm hroot w'
  have hslot:=periodic_port_slot' hT hU hn hl' hk' hr'
  have hreal : U.ports[2*(8*l'+k')+r']!<special U := by
    rw [periodic_special hU];omega
  have hun := hready u hu
  unfold RootChartReady at hun
  split at hun
  · rename_i h
    subst u
    change networkMap kind n T U (special T)=_ at he
    rw [networkMap_special] at he
    omega
  · split at hun
    · rename_i h
      subst u
      change networkMap kind n T U (win T)=_ at he
      rw [networkMap_win] at he
      unfold win at he
      omega
    · obtain ⟨hus,hux,_⟩:=hun
      obtain ⟨a,ha',hallow,himage,he'⟩:=target_port_reflect hT hU hn hg hl' hk' hr' hus hux he
      exact ⟨a,ha',hallow,himage,by simpa only [he'] using wu⟩

end HyperbolicBugma.GlobalTransport

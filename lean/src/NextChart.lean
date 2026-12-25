import MoveChoicesChart
import PortChartData
import DistanceTransport
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem ordinary_pose_parts {n : Nat} {T : Network} (hT : buildPeriodic n=some T) {u : Nat} (hu : u<special T) :
    u/4<(pFrames n).size ∧ u%4<4 := by
  rw [periodic_special hT] at hu
  omega

theorem mapped_pose_lt {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hg : kind.good n) {u : Nat} (hu : u<special T)
    (hx : kind.query (pFrames 4)[u/4]!.c0) :
    networkMap kind n T U u<special U := by
  have hu' := ordinary_pose_parts (buildPeriodic_reference hT) hu
  have he:=window_index_frame hg hu'.1 hx
  rw [networkMap_ordinary hu,periodic_special hU]
  unfold mapPose
  omega

theorem base_window {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hg : kind.good n) {u : Nat} (hu : u<special T)
    (hq : ∀ x∈queries refAtlas u,kind.query x) :
    U.base[networkMap kind n T U u]! = T.base[u]!.map (fun (d,v)=>(d,networkMap kind n T U v)) := by
  have hu' := ordinary_pose_parts (buildPeriodic_reference hT) hu
  have he : 4*(u/4)+u%4=u := by omega
  have hx : kind.query (pFrames 4)[u/4]!.c0 := by
    rw [← row_center_eq (pFrames 4) (u/4) hu'.1]
    have hm:=query_center refAtlas (u/4) (u%4) hu'.2
    rw [he] at hm
    exact hq _ hm
  have ht:=window_index_frame hg hu'.1 hx
  rw [networkMap_ordinary hu]
  unfold mapPose
  have hbase:=periodic_base (buildPeriodic_reference hT) hu'.1 hu'.2
  rw [he] at hbase
  rw [periodic_base hU ht.1 hu'.2,hbase]
  -- replace the expressed quotient/remainder once, not under the goal
  apply move_window hT hU hg hu'.1 hu'.2
  simpa only [he] using hq

theorem normal_root_query {kind : WindowKind} {T : Network} (hT : periodicReference=some T)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l) :
    T.ports[2*(8*l+k)+r]!<special T ∧
    kind.query (pFrames 4)[T.ports[2*(8*l+k)+r]!/4]!.c0 := by
  have he:=reference_port_slot hT hl hk hr
  refine ⟨?_,?_⟩
  · rw [periodic_special (buildPeriodic_reference hT)]
    omega
  · rw [he.2]
    exact allowed_port_query ha hk false

theorem networkMap_port {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l) :
    U.ports[2*(8*(kind.layerImage n l)+k)+r]! =
      networkMap kind n T U T.ports[2*(8*l+k)+r]! := by
  rw [networkMap_ordinary (normal_root_query hT hl hk hr ha).1]
  exact periodic_port_chart hT hU hn hg hl hk ha (allowed_port_query ha hk false) r hr

theorem map_pair_filter {xs : List (Nat×Nat)} {f : Nat→Nat} (d : Nat) :
    (((xs.map (fun (a,b)=>(a,f b))).filter (fun p=>p.1==d)).map Prod.snd) =
      ((xs.filter (fun p=>p.1==d)).map Prod.snd).map f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    rcases x with ⟨a,b⟩
    by_cases hd : a=d
    · simp [hd,ih]
    · simp [hd,ih]

theorem next_special_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n)
    {l k r : Nat} (hl : l<4) (hk : k<8) (hr : r<2) (ha : kind.allowedLayer l)
    (hq : ∀ x∈queries refAtlas T.ports[2*(8*l+k)+r]!,kind.query x) :
    next U (2*(8*(kind.layerImage n l)+k)+r) (networkMap kind n T U (special T)) =
      (next T (2*(8*l+k)+r) (special T)).map (networkMap kind n T U) := by
  rw [networkMap_special]
  unfold next
  simp only [beq_self_eq_true,if_true]
  rw [networkMap_port hT hU hn hg hl hk hr ha,
      base_window hT hU hg (normal_root_query hT hl hk hr ha).1 hq]
  rw [show (2*(8*(kind.layerImage n l)+k)+r)%2=r by omega, show (2*(8*l+k)+r)%2=r by omega]
  exact map_pair_filter _

theorem next_win_chart {kind : WindowKind} {n : Nat} {T U : Network} (r s : Nat) :
    next U s (networkMap kind n T U (win T)) = (next T r (win T)).map (networkMap kind n T U) := by
  rw [networkMap_win]
  have h0 : win T≠special T := by unfold win;omega
  have h1 : win U≠special U := by unfold win;omega
  have h2 : special T≤win T := by unfold win;omega
  have h3 : special U≤win U := by unfold win;omega
  simp [next,h0,h1,h2,h3]

theorem next_cut_chart {kind : WindowKind} {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hn : 3≤n) (hg : kind.good n)
    {u : Nat} (hu : u<special T) (hx : kind.query (pFrames 4)[u/4]!.c0)
    (hc : T.cut[u/4]!.isSome=true) (r s : Nat) :
    next U s (networkMap kind n T U u) = (next T r u).map (networkMap kind n T U) := by
  have hb:=mapped_pose_lt hT hU hg hu hx
  have hparts:=ordinary_pose_parts (buildPeriodic_reference hT) hu
  have hcut:=periodic_cut_chart hT hU hn hg hparts.1 hx
  have hm : (networkMap kind n T U u)/4=windowIndex kind n (u/4) := by rw [networkMap_ordinary hu];unfold mapPose;omega
  have hc' : U.cut[(networkMap kind n T U u)/4]!.isSome=true := by rw [hm,hcut,hc]
  have hne : u≠special T := by omega
  have hne' : networkMap kind n T U u≠special U := by omega
  simp [next,hne,hne',Nat.not_le.mpr hu,Nat.not_le.mpr hb,hc,hc']

end HyperbolicBugma.GlobalTransport

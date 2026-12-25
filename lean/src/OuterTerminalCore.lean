import OuterTransferCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances
set_option maxHeartbeats 2000000
theorem class_group_allowed {kind : WindowKind} {gi : Nat} (hc : gi∈repClass kind) :
    groupAllowed kind groups[gi]! := by
  cases kind with
  | first=>exact (first_group_ready hc).1
  | middle j=>exact (middle_group_ready hc j).1
  | last=>exact (last_group_ready hc).1
  | single j=>
    have he : gi=6:=by simpa [repClass,singleGroups] using hc
    subst gi
    intro i hi
    have H := List.all_eq_true.mp group_allowed_checked 6 (by decide : 6∈List.range 13)
    have H' := of_decide_eq_true (List.all_eq_true.mp H i hi)
    exact H'

/-- All terminal cut poses admitted by the checked reference are one of
the two exact legal carrier poses for a port, not merely its position. -/
theorem ref_cut_port {kind : WindowKind} {T : Network} (hcheck : checkReference T=true)
    {root gi u : Nat} (hr : root<64) (hi : ownerGroup root=some gi)
    (hg : groupAllowed kind groups[gi]!)
    (hu : u<special T) (hp : present (table T root) u=true) (hc : T.cut[u/4]!.isSome=true) :
    ∃ j,j<64 ∧ kind.allowedLayer (j/16) ∧ T.ports[j]! =u := by
  obtain ⟨g,hg',_,hs,hw⟩:=root_window_group (root_window_test hcheck hr).1
  have he:g=gi:=Option.some.inj (hg'.symm.trans hi)
  subst g
  have H:=hw u (by omega)
  unfold rootWindowAt at H
  have hns:u≠special T:=by omega
  have hnwin:u≠win T:=by unfold win;omega
  simp [hp,hnwin,hns,hc] at H
  cases hf : T.ports.toList.findIdx? (fun x=>x==u) with
  | none=>simp [hf] at H
  | some j=>
    have hmem:j/2∈groups[gi]!:=by simpa [hf,List.contains_iff_mem] using H
    have hgroup:=hg _ hmem
    obtain ⟨hj,hju,_⟩:=List.findIdx?_eq_some_iff_getElem.mp hf
    have hb:j<T.ports.size:=by simpa using hj
    have he : T.ports[j]! =u := by
      rw [getElem!_pos T.ports j hb]
      simpa using beq_iff_eq.mp hju
    refine ⟨j,by omega,?_,he⟩
    rw [show j/16=j/2/8 by omega]
    exact hgroup.2

theorem walk_present_of_check {T : Table} {root : Nat} {next : Nat→List Nat}
    (hc : check T root next=true) {u v k : Nat} (w : Walk next u v k)
    (hp : present T u=true) : present T v=true := by
  induction w with
  | nil=>exact hp
  | cons he _ ih=>exact ih (checked_present_closed hc _ hp _ he)

/-- A reached cut must be an exact legal port pose, not merely a
position. Its reference port lies in the source's allowed chart and
maps to a legal port of the actual arbitrary-depth map. -/
theorem outer_reached_port_of_walk {n l k r : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hl : l<n) (hk : k<8) (hr : r<2)
    {p h i : Nat} (hp : p<(pFrames n).size) (hh : h<4)
    (hc : U.cut[p]!.isSome=true)
    (w : Walk (next U (2*(8*l+k)+r)) (special U) (4*p+h) i) :
    ∃ l'<n,∃ k'<8,∃ r'<2,U.ports[2*(8*l'+k')+r']! = 4*p+h := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hR:=rootRep_geometry hn hl (k:=k)
  have hclass:=rootRep_class (n:=n) (l:=l) hk hr
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  have hroot : root<64 := by have hRep:rep.layer<4:=hR.1;dsimp [root];omega
  obtain ⟨u,hw',hrdy,hm⟩:=all_prefix_chart hT hU hcheck hsingle hn hl hk hr w
  have huActual:4*p+h<special U:=by rw [periodic_special hU];omega
  obtain ⟨hu,hx,_⟩:=ready_ordinary hrdy hm huActual
  have hpu:u/4<(pFrames 4).size:=(ordinary_pose_parts (buildPeriodic_reference hT) hu).1
  have hm':=hm
  rw [networkMap_ordinary hu] at hm'
  have hp':p=windowIndex rep.kind n (u/4):=by
    change 4*windowIndex rep.kind n (u/4)+u%4=4*p+h at hm'
    omega
  have hcu:T.cut[u/4]!.isSome=true:=by
    rw [←periodic_cut_chart hT hU hn hR.2.1 hpu hx,←hp'];exact hc
  have hpres:=walk_present_of_check hready.1 hw' (checked_present_root hready.1)
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract hclass
  obtain ⟨z,hz,hallow,hzu⟩:=ref_cut_port hcheck hroot hgi (class_group_allowed hcl) hu hpres hcu
  let l':=rep.kind.layerImage n (z/16)
  let k':=z/2%8
  let r':=z%2
  have hl':l'<n:=WindowKind.layerImage_lt hn hR.2.1 hallow
  have hk':k'<8:=by dsimp [k'];omega
  have hr':r'<2:=by dsimp [r'];omega
  have hz':2*(8*(z/16)+k')+r'=z:=by dsimp [k',r'];omega
  have hmap:=networkMap_port hT hU hn hR.2.1 (show z/16<4 by omega) hk' hr' hallow
  rw [hz',hzu,hm] at hmap
  exact ⟨l',hl',k',hk',r',hr',hmap⟩
end HyperbolicBugma.GlobalTransport

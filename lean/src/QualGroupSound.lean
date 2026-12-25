import QualGroupCheck
import GroupExtendedBridge
import OuterTerminalCore
import ExtendedAllowed
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 2000000

def QualAll : Prop := ∀ gi<13,qualBatch [gi]=true

theorem qual_ref {T:Network} (hT:periodicReference=some T) (hQ:QualAll) {gi root u k:Nat}
    (hr:root<64) (hg:ownerGroup root=some gi)
    (w:FastDistances.Walk (next T root) (special T) u k) :
    ∃ N:ThinNetwork, T=thick N ∧ N.atlas=directPeriodicAtlas 4 ∧
      qualOrdinary N gi u=true ∧ qualRoot N gi root=true := by
  unfold periodicReference at hT
  rw [buildNetwork_thin] at hT
  cases hB:buildThin (periodicAtlas 4) with
  | none => rw [hB] at hT; contradiction
  | some N =>
    rw [hB] at hT
    have he : thick N=T:=Option.some.inj hT
    subst T
    have hA:N.atlas=directPeriodicAtlas 4:=by rw [directPeriodicAtlas_eq];exact buildThin_atlas hB
    have H:=hQ gi (owner_group_lt hg)
    have HQ : qualGroup N gi=true:=by simpa [qualBatch,hB] using H
    have hP:periodicReference=some (thick N):=by unfold periodicReference;rw [buildNetwork_thin,hB];rfl
    have hS : N.ports.size=64:=periodic_ports_size (buildPeriodic_reference hP)
    have hmem:=group_root_mem (show root<N.ports.size by omega) hg
    rw [←nextThin_eq] at w
    exact ⟨N,rfl,hA,qual_reached HQ hmem w,qual_first HQ hmem⟩

theorem qual_cut_find {T:Network} (hT:periodicReference=some T) (hQ:QualAll)
    {gi root u k:Nat} (hr:root<64) (hg:ownerGroup root=some gi)
    (w:FastDistances.Walk (next T root) (special T) u k)
    (hu:u<special T) (hc:T.cut[u/4]!.isSome=true) :
    ∃ j, T.ports.toList.findIdx? (fun x=>x==u)=some j ∧ j/2∈groups[gi]! := by
  obtain ⟨N,rfl,hA,H,_⟩:=qual_ref hT hQ hr hg w
  have ht := (Bool.and_eq_true_iff.mp H).1
  unfold qualTerminal at ht
  have hsp : u<sp N:=hu
  have hnsp : u≠sp N:=by omega
  have hnwin : u≠wn N:=by unfold wn;omega
  change N.cut[u/4]!.isSome=true at hc
  simp only [hnsp,hnwin,beq_iff_eq,if_false,show ¬u≥sp N by omega,hc,if_true] at ht
  cases hf:N.ports.toList.findIdx? (fun x=>x==u) with
  | none=>simp [hf] at ht
  | some j=>exact ⟨j,hf,by simpa [hf,List.contains_iff_mem] using ht⟩

theorem qual_queries {T:Network} (hT:periodicReference=some T) (hQ:QualAll)
    {kind:WindowKind} {gi root u k:Nat} (hr:root<64)
    (hg:ownerGroup root=some gi) (hcl:gi∈repClass kind)
    (w:FastDistances.Walk (next T root) (special T) u k) :
    RootChartReady kind T root u := by
  obtain ⟨N,rfl,hA,H,Hroot⟩:=qual_ref hT hQ hr hg w
  unfold RootChartReady
  by_cases hs:u=special (thick N)
  · simp only [hs,if_true]
    have HQ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp Hroot).1).1
    change (quickQueryPoints N.atlas N.ports[root]!).all (qualFastZone gi)=true at HQ
    rw [quickQueryPoints_eq,show qualFastZone gi=qualZone gi from funext (qual_fast_zone_eq gi)] at HQ
    have hat:=periodic_network_atlas (buildPeriodic_reference hT)
    intro x hx
    apply extended_allowed_query hcl
    exact List.all_eq_true.mp HQ x (by simpa only [show N.atlas=(thick N).atlas from rfl,hat] using hx)
  · simp only [hs,if_false]
    by_cases hw:u=win (thick N)
    · simp [hw]
    · simp only [hw,if_false]
      have ht := (Bool.and_eq_true_iff.mp H).1
      have hs' :u≠sp N:=hs
      have hw' :u≠wn N:=hw
      unfold qualTerminal at ht
      simp only [hs',hw',beq_iff_eq,if_false] at ht
      have hu:u<sp N:=by by_cases h:u≥sp N <;> simp_all
      have hAt:=periodic_network_atlas (buildPeriodic_reference hT)
      by_cases hc:N.cut[u/4]!.isSome=true
      · obtain ⟨j,hf,hmem⟩:=qual_cut_find hT hQ hr hg w hu hc
        have hq:=root_port_find hT (class_group_allowed hcl) hf hmem
        exact ⟨hu,hq.2,by simp [show (thick N).cut=N.cut from rfl,hc]⟩
      · have hn:N.cut[u/4]!.isSome=false:=by simpa using hc
        have HQ := (Bool.and_eq_true_iff.mp H).2
        simp only [show ¬u≥sp N by omega,decide_false,hn,Bool.false_or,Bool.false_eq_true,if_false] at HQ
        have hqq := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp HQ).1).1
        rw [quickQueryPoints_eq,show qualFastZone gi=qualZone gi from funext (qual_fast_zone_eq gi)] at hqq
        have hh:∀ x∈queries refAtlas u,kind.query x:=by
          intro x hx
          apply extended_allowed_query hcl
          exact List.all_eq_true.mp hqq x (by simpa only [show N.atlas=(thick N).atlas from rfl,hAt] using hx)
        have hb:= (ordinary_pose_parts (buildPeriodic_reference hT) hu).1
        have hq:kind.query (pFrames 4)[u/4]!.c0:=by
          rw [←row_center_eq (pFrames 4) (u/4) hb]
          have hm:=query_center refAtlas (u/4) (u%4) (by omega)
          rw [show 4*(u/4)+u%4=u by omega] at hm
          exact hh _ hm
        exact ⟨hu,hq,fun _=>hh⟩
theorem qual_prefix {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ:QualAll) (hn : 3≤n) {l k r u d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) u d) :
    let rep:=rootRep n l k
    let root:=2*(8*rep.layer+k)+r
    ∃ v,FastDistances.Walk (next T root) (special T) v d ∧
      RootChartReady rep.kind T root v ∧ networkMap rep.kind n T U v=u := by
  dsimp only
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have g:=rootRep_geometry hn hl (k:=k)
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract (rootRep_class (n:=n) (l:=l) hk hr)
  have hroot : root<64 := by have h:=g.1;change rep.layer<4 at h;dsimp [root];omega
  let S:=fun v=>∃ j,FastDistances.Walk (next T root) (special T) v j
  have hready:∀ v,S v→RootChartReady rep.kind T root v:=by
    intro v h
    obtain ⟨j,W⟩:=h
    exact qual_queries hT hQ hroot hgi hcl W
  let f:=networkMap rep.kind n T U
  have hm := fun a h=>root_next_chart hT hU hn g.2.1 g.1 hk hr g.2.2.1 (hready a h)
  have hclosed:∀ a,S a→∀ b∈next T root a,S b:=by
    intro a ha b hb
    obtain ⟨j,W⟩:=ha
    exact ⟨j+1,walk_append W (FastDistances.Walk.cons hb (FastDistances.Walk.nil _))⟩
  have hstart:S (special T):=⟨0,FastDistances.Walk.nil _⟩
  have himage : rep.kind.layerImage n rep.layer=l:=g.2.2.2
  have w' : FastDistances.Walk (next U (2*(8*(rep.kind.layerImage n rep.layer)+k)+r)) (f (special T)) u d := by
    rw [himage]
    simpa only [f,networkMap_special] using w
  obtain ⟨v,hv,he,ww⟩:=walk_chart_reflect hclosed hm hstart w'
  exact ⟨v,ww,hready v hv,he⟩
end HyperbolicBugma.GlobalTransport

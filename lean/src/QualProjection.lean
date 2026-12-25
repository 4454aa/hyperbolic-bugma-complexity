import QualGroupSound
import WireProjectionAll
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.FastDistances HyperbolicBugma.Segments HyperbolicBugma.RecursivePhysical HyperbolicBugma.LockCheck
set_option maxHeartbeats 2000000

theorem qual_group_wire_checked :
    (List.range 13).all (fun gi=>groups[gi]!.all (fun s=>groups[gi]!.all (fun t=>
      if s==t then true else match refWireOf s t with
      | none=>false
      | some w=>w.weight≤10000)))=true := by native_decide

theorem qual_group_wire {gi s t:Nat} (hg:gi<13) (hs:s∈groups[gi]!) (ht:t∈groups[gi]!) (hne:s≠t) :
    ∃ w,w∈refWires ∧ w.src=s ∧ w.dst=t ∧ w.weight≤10000 := by
  have H:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp qual_group_wire_checked gi (List.mem_range.mpr hg)) s hs) t ht
  simp only [beq_eq_false_iff_ne.mpr hne,if_false] at H
  cases he:refWireOf s t with
  | none=>simp [he] at H
  | some w=>
    obtain ⟨hm,hsrc,hdst⟩:=refWire_lookup he
    exact ⟨w,hm,hsrc,hdst,by simpa [he] using H⟩

theorem owner_group_mem {root gi:Nat} (hg:ownerGroup root=some gi) : root/2∈groups[gi]! := by
  unfold ownerGroup at hg
  obtain ⟨hi,hm,_⟩:=List.findIdx?_eq_some_iff_getElem.mp hg
  rw [getElem!_pos groups gi hi];exact List.contains_iff_mem.mp hm

theorem qual_terminal_port {T:Network} (hT:periodicReference=some T) (hQ:QualAll)
    {gi root a k r d:Nat} (hr:root<64) (hg:ownerGroup root=some gi)
    (ha:a<4) (hk:k<8) (hR:r<2)
    (w:FastDistances.Walk (next T root) (special T) T.ports[2*(8*a+k)+r]! d) :
    8*a+k∈groups[gi]! := by
  let u:=T.ports[2*(8*a+k)+r]!
  have hslot:=reference_port_slot hT ha hk hR
  have hu:u<special T:=by rw [periodic_special (buildPeriodic_reference hT)];have H:=hslot.1;change u/4<(pFrames 4).size at H;omega
  have hc:T.cut[u/4]!.isSome=true:=by
    rw [periodic_cut (buildPeriodic_reference hT) hslot.1,hslot.2,ports_mem_iff]
    exact ⟨a,ha,k,hk,rfl⟩
  obtain ⟨z,hf,hmem⟩:=qual_cut_find hT hQ hr hg w hu hc
  obtain ⟨hj,hju,_⟩:=List.findIdx?_eq_some_iff_getElem.mp hf
  have hb:z<T.ports.size:=by simpa using hj
  have hz:z<64:=by rw [periodic_ports_size (buildPeriodic_reference hT)] at hb;omega
  have hzu:T.ports[z]! =u:=by rw [getElem!_pos T.ports z hb];simpa using beq_iff_eq.mp hju
  let a':=z/16
  let k':=z/2%8
  let r':=z%2
  have ha':a'<4:=by omega
  have hk':k'<8:=by omega
  have hr':r'<2:=by omega
  have hz':2*(8*a'+k')+r'=z:=by dsimp [a',k',r'];omega
  have hslot':=reference_port_slot hT ha' hk' hr'
  rw [hz',hzu,hslot.2] at hslot'
  obtain ⟨hl',hk''⟩:=portPoint_inj hk hk' hslot'.2
  have he:8*a+k=z/2:=by dsimp [a',k'] at hl' hk'';omega
  rwa [he]

theorem qual_port_project {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ:QualAll) (hn : 3≤n) {l k r l' k' r' d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2) (hl' : l'<n) (hk' : k'<8) (hr' : r'<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) U.ports[2*(8*l'+k')+r']! d)
    (get : Nat→Seed) :
    ∃ m,WPath (@RecursivePhysical.Edge n) ⟨8*l+k,stockLabels n get⟩ ⟨8*l'+k',stockLabels n get⟩ m ∧ m≤10000 := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hgeom:=rootRep_geometry hn hl (k:=k)
  have hrep : rep.layer<4:=hgeom.1
  have hroot : root<64:=by dsimp [root];omega
  obtain ⟨v,hwalk,hready,hm⟩:=qual_prefix hT hU hQ hn hl hk hr w
  have hslot:=periodic_port_slot' hT hU hn hl' hk' hr'
  have hreal : U.ports[2*(8*l'+k')+r']!<special U := by
    rw [periodic_special hU];have:=hslot.1;omega
  obtain ⟨hv,hx,_⟩:=ready_ordinary hready hm hreal
  obtain ⟨a,ha,hallow,himage,he⟩:=target_port_reflect hT hU hn hgeom.2.1 hl' hk' hr' hv hx hm
  rw [he] at hwalk
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract (rootRep_class (n:=n) (l:=l) hk hr)
  have hs:root/2=8*rep.layer+k:=by dsimp [root];omega
  have hsm:=owner_group_mem hgi
  change root/2∈groups[gi]! at hsm
  rw [hs] at hsm
  have htm:=qual_terminal_port hT hQ hroot hgi ha hk' hr' hwalk
  have hsrcImg : imagePort rep.kind n (8*rep.layer+k)=8*l+k := by rw [imagePort_regular hk,hgeom.2.2.2]
  have hdstImg : imagePort rep.kind n (8*a+k')=8*l'+k' := by rw [imagePort_regular hk',himage]
  by_cases hEq:8*rep.layer+k=8*a+k'
  · have hp:8*l+k=8*l'+k':=hsrcImg.symm.trans ((congrArg (imagePort rep.kind n) hEq).trans hdstImg)
    rw [hp];exact ⟨0,WPath.nil _,by omega⟩
  · obtain ⟨v,hm,hvs,hvd,hvc⟩:=qual_group_wire (owner_group_lt hgi) hsm htm hEq
    have hsa:rep.kind.allowedLayer (v.src/8) := by
      rw [hvs,show (8*rep.layer+k)/8=rep.layer by omega];exact hgeom.2.2.1
    have hda:rep.kind.allowedLayer (v.dst/8) := by
      rw [hvd,show (8*a+k')/8=a by omega];exact hallow
    have hedge:=mapped_refWire_edge (get:=get) hn hgeom.2.1 hm hsa hda
    rw [hvs,hvd,hsrcImg,hdstImg] at hedge
    exact ⟨v.weight,by simpa using WPath.cons hedge (WPath.nil _),hvc⟩
theorem qual_win_port {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ:QualAll) (hn : 3≤n) {l k r d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2)
    (w : FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) (win U) d) :
    l=0 ∧ k=5 := by
  let rep:=rootRep n l k
  let root:=2*(8*rep.layer+k)+r
  have hgeom:=rootRep_geometry hn hl (k:=k)
  have hroot : root<64:=by have h:=hgeom.1;change rep.layer<4 at h;dsimp [root];omega
  obtain ⟨v,H,hR,he⟩:=qual_prefix hT hU hQ hn hl hk hr w
  have hv:v=win T:=root_ready_map_inj hT hU hgeom.2.1 hR (Or.inr (Or.inl rfl))
    (he.trans networkMap_win.symm)
  subst v
  obtain ⟨gi,hgi,hcl⟩:=classOK_extract (rootRep_class (n:=n) (l:=l) hk hr)
  obtain ⟨N,rfl,hA,H',_⟩:=qual_ref hT hQ hroot hgi H
  have ht:qualTerminal N gi (win (thick N))=true:=(Bool.and_eq_true_iff.mp H').1
  unfold qualTerminal at ht
  have hsp:win (thick N)≠sp N:=by change special (thick N)+1≠special (thick N);omega
  have hwin:win (thick N)=wn N:=rfl
  simp only [hwin,show wn N≠sp N from hwin ▸ hsp,beq_iff_eq,if_false,if_true] at ht
  have heG:gi=4:=ht
  subst gi
  have hm:=owner_group_mem hgi
  change root/2∈groups[4]! at hm
  have hh:root/2=5:=by simpa [groups] using hm
  have hs:root/2=8*rep.layer+k:=by dsimp [root];omega
  have hL:rep.layer=0:=by omega
  have hK:k=5:=by omega
  have hl0:l=0:=by
    have hallow:=hgeom.2.2.1
    have himage:=hgeom.2.2.2
    change rep.kind.allowedLayer rep.layer at hallow
    change rep.kind.layerImage n rep.layer=l at himage
    rw [hL] at hallow himage
    cases hkind:rep.kind <;> simp [hkind,WindowKind.allowedLayer,WindowKind.layerImage] at hallow himage <;> omega
  exact ⟨hl0,hK⟩
end HyperbolicBugma.GlobalTransport

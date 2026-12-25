import WireLiftGeom
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport HyperbolicBugma.RecursivePhysical
set_option maxHeartbeats 2000000

theorem relaxed_wire_lift {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l p q c r : Nat} (hl : l<n)
    (hw : (p,q,c)∈wires (l+1==n)) (hr : r<2) :
    ∃ d,d≤2*c ∧ FastDistances.Walk (next U (2*(8*l+portCode p)+r)) (special U)
      U.ports[2*(8*l+portCode q)]! d := by
  let u:=8*l+portCode p
  let v:=8*l+portCode q
  let rep:=rootRep n (u/8) (u%8)
  let b:=parentRef n l p
  have h:=ref_parent_geometry hn hl hw
  change b<4 ∧ rep.kind.allowedLayer b ∧ rep.kind.allowedLayer (b+portCode q/8) ∧
    rep.kind.layerImage n b=l ∧ rep.layer=b+portCode p/8 at h
  have hpp:portCode p<16:=by
    rcases portCode_cut (wire_ports hw).1.1 with hh|hh|hh <;> omega
  have hqq:portCode q<16:=by
    rcases portCode_cut (wire_ports hw).2.1 with hh|hh|hh <;> omega
  have hpn:u/8<n:=by
    have hsh:=wire_shape hl hw
    have h1 : u/8=l+portCode p/8:=by dsimp [u];omega
    rw [h1]
    by_cases hp:portCode p<8
    · omega
    · have hnb:l+1<n:=by
        rcases hsh with hsh|hsh|hsh
        · rcases hsh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [portCode] at hp
        · rcases hsh.1 with rfl|rfl|rfl|rfl <;> simp [portCode] at hp
        · exact hsh.1
      omega
  have hg:=rootRep_geometry hn hpn (k:=u%8)
  change rep.layer<4 ∧ rep.kind.good n ∧ rep.kind.allowedLayer rep.layer ∧
    rep.kind.layerImage n rep.layer=u/8 at hg
  let z : RefWire:=⟨b,p,q,c⟩
  have hbot:=image_bottom hn hg.2.1 h.2.1
  rw [h.2.2.2.1] at hbot
  have hz:z∈refWires:=by
    unfold refWires
    apply List.mem_flatMap.mpr
    refine ⟨b,List.mem_range.mpr h.1,?_⟩
    apply List.mem_map.mpr
    exact ⟨(p,q,c),by rwa [←hbot],rfl⟩
  obtain ⟨d,hd,htrip⟩:=lift_trip hz hr
  have hs:z.src=8*rep.layer+u%8:=by
    change 8*b+portCode p=8*rep.layer+u%8
    rw [h.2.2.2.2]
    dsimp [u];omega
  let a:=b+portCode q/8
  let k:=v%8
  have hv:z.dst=8*a+k:=by
    change 8*b+portCode q=_
    dsimp [a,k,v];omega
  have ha:a<4:=by
    have hh:=h.2.2.1
    change rep.kind.allowedLayer a at hh
    cases hh' : rep.kind <;> simp [hh',WindowKind.allowedLayer] at hh <;> omega
  have hallow:rep.kind.allowedLayer a:=h.2.2.1
  have htarget:8*(rep.kind.layerImage n a)+k=v:=by
    have hcode:=imagePort_code (n:=n) h.2.1 (wire_ports hw).2.1
    rw [h.2.2.2.1] at hcode
    change imagePort rep.kind n z.dst=v at hcode
    rwa [hv,imagePort_regular (by dsimp [k];omega : k<8)] at hcode
  rw [hs,hv] at htrip
  have htt:= (arbitrary_transport_witness_and_bound hT hU hcheck hsingle hn hpn
    (by omega : u%8<8) hr ha (show k<8 by dsimp [k];omega) (by decide : 0<2) hallow
    (by simpa only [Nat.add_zero] using htrip)).1
  change FastDistances.Walk (next U (2*(8*(u/8)+u%8)+r)) (special U)
    U.ports[2*(8*(rep.kind.layerImage n a)+k)+0]! d at htt
  rw [show 8*(u/8)+u%8=u by omega,htarget,Nat.add_zero] at htt
  exact ⟨d,hd,htt⟩
end HyperbolicBugma.GlobalTransport

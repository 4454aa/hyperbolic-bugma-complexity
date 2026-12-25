import WorldWirePorts
import SafeWireWordCoverage
import WireLiftGeom
import TimerPoseIdentify
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] timerBoard timerInitialGeometry periodicAtlas pFrames compactIndex compactFrames cuts

/-- The finite reference words prove the upper transport for arbitrary
timer size, independently of the lower-bound graph BFS. -/
theorem action_wire_of_world_words {n : Nat} (hn : 3≤n) {U : Network}
    (hU : buildPeriodic n=some U)
    (hcert : worldWireChecked=true) : ActionWireWitness n U := by
  intro d l p q c hclean hrev hl hw hsrc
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
  have hclass : classOK rep.kind rep.layer (u%8) 0=true :=
    rootRep_class (n:=n) (l:=u/8) (by omega) (by decide)

  obtain ⟨c,hc,hMatch⟩:=List.any_eq_true.mp (List.all_eq_true.mp safeWireWordCoverageVerified z hz)
  unfold matchWireWord at hMatch
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hMatch
  obtain ⟨⟨hcS,hcT⟩,hLen⟩:=hMatch
  obtain ⟨gi,hgi,hmem⟩:=classOK_extract hclass
  have hCG : ownerGroup c.src=some gi := by rw [hcS,hs];simpa using hgi
  have hWord := hcert
  simp only [worldWireChecked,Bool.and_eq_true] at hWord
  have H:=List.all_eq_true.mp hWord.2 c hc
  unfold worldWireOne at H
  rw [hCG] at H
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at H
  have hCS : c.src/2=8*rep.layer+u%8:=by omega
  have hCT : c.dst/2=8*a+k:=by omega
  have hRun : worldWireRun worldWireMap gi (wireRefFrame (8*rep.layer+u%8)) c.dirs =
      some (wireRefFrame (8*a+k)) := by
    rw [←hCS,←hCT]
    exact H.2
  have hPS:=worldWire_chart_port hn hg.2.1 hg.1 (by omega : u%8<8) hg.2.2.1 hcert
  have hPT:=worldWire_chart_port hn hg.2.1 ha (by omega : k<8) hallow hcert
  let lS:=rep.kind.layerImage n rep.layer
  let bS:=(u%8)/4
  let jS:=(u%8)%4
  let lD:=rep.kind.layerImage n a
  let bD:=k/4
  let jD:=k%4
  let pS:=compactIndex n lS bS cuts[jS]!.p
  let hS:=compactHeading n lS bS cuts[jS]!.p cuts[jS]!.h
  let pD:=compactIndex n lD bD cuts[jD]!.p
  let hD:=compactHeading n lD bD cuts[jD]!.p cuts[jD]!.h
  have hLS : lS=u/8:=hg.2.2.2
  have hLD : 8*lD+k=v:=htarget
  have hSL : lS<n:=by omega
  have hDL : lD<n:=by
    cases hh' : rep.kind <;> simp [lD,hh',WindowKind.layerImage,WindowKind.good,WindowKind.allowedLayer] at hg hallow ⊢ <;> omega
  have hBS:bS<2:=by dsimp [bS];omega
  have hJS:jS<4:=by dsimp [jS];omega
  have hBD:bD<2:=by dsimp [bD];omega
  have hJD:jD<4:=by dsimp [jD];omega
  have hCodeS : 8*lS+4*bS+jS=u:=by dsimp [bS,jS];omega
  have hCodeD : 8*lD+4*bD+jD=v:=by dsimp [bD,jD];omega
  have hPortS:=periodic_ports_value hU hSL (by omega : 4*bS+jS<8) 0 (by decide)
    (compact_cut_posePair hn hSL hBS hJS)
  have hPortD:=periodic_ports_value hU hDL (by omega : 4*bD+jD<8) 0 (by decide)
    (compact_cut_posePair hn hDL hBD hJD)
  rw [show 8*lS+(4*bS+jS)=u by omega,Nat.add_zero] at hPortS
  rw [show 8*lD+(4*bD+jD)=v by omega,Nat.add_zero] at hPortD
  have hPortS' : U.ports[2*u]! =4*pS+hS := by simpa only [if_true] using hPortS
  have hPortD' : U.ports[2*v]! =4*pD+hD := by simpa only [if_true] using hPortD
  have hactual:=d.real_port_pose hn hU
  have hsrc' : 8*d.l+4*d.b+d.j=u:=hsrc
  rw [hsrc',hrev] at hactual
  simp only [Bool.false_eq_true,if_false,Nat.add_zero] at hactual
  rw [hPortS'] at hactual
  have hsh:hS<4:=inverseGauge_lt _ _ _
  have hdh:compactHeading n d.l d.b d.c.p d.c.h<4:=inverseGauge_lt _ _ _
  have hpEq:pS=compactIndex n d.l d.b d.c.p ∧ hS=compactHeading n d.l d.b d.c.p d.c.h:=by omega
  obtain ⟨q,qh,hPath,hEnd⟩:=world_wire_run_path hn hg.2.1 d.hvalid d.hgoal hmem hPS.1 hPS.2.1 hPS.2.2 hRun
  have he:=framePose_unique hPT.1 hEnd hPT.2.2
  change q=pD ∧ qh=hD at he
  obtain ⟨rfl,rfl⟩:=he
  change ActionPosePath _ _ _ _ (pS,hS) (pD,hD) c.dirs.length at hPath
  rw [hpEq.1,hpEq.2] at hPath
  exact ⟨pD,hD,c.dirs.length,inverseGauge_lt _ _ _,hLen,hPortD',hPath⟩
end HyperbolicBugma.GlobalTransport

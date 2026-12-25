import ActionWireCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] timerBoard timerInitialGeometry periodicAtlas pFrames compactIndex compactFrames stockList seeds

theorem normal_wire_of_action_witness {n : Nat} (hn : 3≤n) {U : Network}
    (hU : buildPeriodic n=some U) (hwitness : ActionWireWitness n U) :
    NormalWireLifts n := by
  intro d l p q c hclean hrev hl hw hsrc
  obtain ⟨a,ah,m,hah,hm,hpose,hP⟩:=hwitness d l p q c hclean hrev hl hw hsrc
  let i:=8*l+portCode q
  have hi:i<8*n:=wire_target_bound hl hw
  have C:=d.carrierActual hn
  rw [d.phys_canonical] at C
  obtain ⟨b,bh,hpath,hcar,hfree⟩:=timerBoard_action_path d.hvalid d.hgoal (timer_laws_all hn) hP (d.carryFree hn) C
  have hI : 8*(i/8)+4*((i%8)/4)+(i%4)=i:=by omega
  obtain ⟨D,hEq,habs,hDr,hcl⟩:=d.transport_end hn hU
    (l:=i/8) (b:=(i%8)/4) (j:=i%4) (r:=0) (by omega) (by omega) (by omega) (by decide) hah
    (by simpa only [hI,Nat.add_zero] using hpose) hcar
  have hr:D.rev=false:=by
    cases h1:D.rev
    · rfl
    · simp [h1] at hDr
  have habs':D.abs=⟨8*l+portCode q,stockLabels n d.get⟩:=by rwa [hI] at habs
  have hpath':Segments.Path (actualAction (timerInitialGeometry n)) d.phys D.phys m:=by
    rw [d.phys_canonical,hEq]
    exact hpath
  exact ⟨D,hcl hclean,hr,habs',m,hpath',hm⟩
end HyperbolicBugma.GlobalTransport

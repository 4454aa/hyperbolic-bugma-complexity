import ActualTimerBounds
import CutTransportEnd
import WireLiftAll
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.CellList HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.Segments HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A safe actual interpretation of the relaxed normal-to-normal wire
trace, with a canonical target pose. This explicitly isolates the
remaining transport safety/lifting work from the established recurrence. -/
def SafeWireInterpretation (n : Nat) (U : Network) : Prop :=
  ∀ (d : TimerCutData n) (i k : Nat),d.rev=false→i<8*n→
      FastDistances.Walk (next U d.networkRoot) (special U) U.ports[2*i]! k→
      ∃ q h m,h<4 ∧ m≤k ∧ U.ports[2*i]! = 4*q+h ∧
        SafePosePath (timerInitialGeometry n) (inventoryAt (fixedObjects n d.get d.goal)) d.e d.v
          (compactIndex n d.l d.b d.c.p,compactHeading n d.l d.b d.c.p d.c.h) (q,h) m

theorem wire_target_bound {n l p q c : Nat} (hl : l<n)
    (hw : (p,q,c)∈wires (l+1==n)) : 8*l+portCode q<8*n := by
  rcases wire_code_shape hl hw with h|h|h
  · have := h.2;omega
  · rcases h.2 with hq|⟨hl',hq,hq'⟩ <;> omega
  · have := h.2.1; omega

theorem normal_wire_of_safe {n : Nat} (hn : 3≤n) {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hsafe : SafeWireInterpretation n U) : NormalWireLifts n := by
  intro d l p q k hclean hrev hl hw hsrc
  have hs : d.networkRoot=2*(8*l+portCode p) := by
    unfold TimerCutData.networkRoot
    have hsrc':8*d.l+4*d.b+d.j=8*l+portCode p:=hsrc
    rw [hsrc',hrev]
    rfl
  obtain ⟨m,hm,hwalk⟩:=relaxed_wire_lift hT hU hcheck hsingle hn hl hw (r:=0) (by decide)
  simp only [Nat.add_zero,←hs] at hwalk
  let i:=8*l+portCode q
  have hi:i<8*n:=wire_target_bound hl hw
  obtain ⟨a,ah,z,hah,hz,hpose,hP⟩:=hsafe d i m hrev hi hwalk
  have C:=d.carrierActual hn
  rw [d.phys_canonical] at C
  obtain ⟨b,bh,hpath,hcar,hfree⟩:=timerBoard_transport_lift d.hvalid d.hgoal (d.carryFree hn) C hP
  have hI : 8*(i/8)+4*((i%8)/4)+(i%4)=i:=by omega
  obtain ⟨D,hEq,habs,hDr,hcl⟩:=d.transport_end hn hU
    (l:=i/8) (b:=(i%8)/4) (j:=i%4) (r:=0) (by omega) (by omega) (by omega) (by decide) hah
    (by simpa only [hI,Nat.add_zero] using hpose) hcar
  have hr:D.rev=false:=by cases h1:D.rev <;> simp_all
  have habs':D.abs=⟨8*l+portCode q,stockLabels n d.get⟩:=by rwa [hI] at habs
  have hpath':Segments.Path (actualAction (timerInitialGeometry n)) d.phys D.phys z:=by
    rw [d.phys_canonical,hEq]
    exact live_path_actual hpath
  exact ⟨D,hcl hclean,hr,habs',z,hpath',by omega⟩
end HyperbolicBugma.GlobalTransport

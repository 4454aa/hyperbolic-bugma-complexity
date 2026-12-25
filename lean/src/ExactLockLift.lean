import LockLift
import SeedAllowed
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns HyperbolicBugma.FirstReturn HyperbolicBugma.LockTheorems
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
open HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem clean_lock_lift_exact {n : Nat} (hn : 3≤n) (d : TimerCutData n) (hc : d.clean) (hrev : d.rev=false)
    {j : Nat} (hj : j<4) {q : Lock}
    (hcross : (seedLock d.seed).cross (decodePort d.j)=some (decodePort j,q)) :
    ∃ r : Seed,∃ hr : r∈seeds,
      r.atPort=j ∧ seedLock r=q ∧ (d.returned r hr).clean ∧
      Segments.Path (actualLiveAction (timerInitialGeometry n)) d.phys (d.returned r hr).phys (seedCost d.seed) := by
  have hcl:d.seed∈LockCheck.clean:=hc _ (by have:=d.hl;have:=d.hb;omega)
  have ha : seedAllowed d.seed=true:=seedAllowed_of_cross d.seed_mem (j:=j) (q:=q) (by rw [show d.seed.atPort=d.j from d.hport];exact hcross)
  have h:=List.all_eq_true.mp seed_logic_checked d.seed d.seed_mem
  simp only [seedLogicCheck,ha,if_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hmin:expectedMinima[slot d.seed]!≠1000000:=by rw [h.2];simp [seedCost];split <;> decide
  obtain ⟨s,r,hr,hne,hclean,hrun⟩:=compact_run_clean hcl hmin
  have hrmem:=clean_seed_mem hclean
  obtain ⟨z,hz⟩:=returnSeed_cut hr
  have hl:=returnSeed_logic hz hr
  have hne':z≠d.seed.atPort:=by rw [←hl.2.1];exact hne
  have hlogical:=seed_label_move d.seed_mem hz hr hne'
  have hrun':CrossingTheorems.Run compactGeometry d.root d.rev compactCut (some s) (seedCost d.seed) := by
    rw [d.root_forward hrev,hrev,←h.2];exact hrun
  obtain ⟨t,htr,hm⟩:=(d.all_runs hn).1 ((compact_normalized_run_iff d.seed_mem d.hroot d.b _).mp hrun')
  let D:=d.returned r hrmem
  have he:t=D.phys:=d.returned_exact hn hrmem (by rw [hl.1];exact hm)
  have hx:=hlogical.2.2.1
  rw [show d.seed.atPort=d.j from d.hport,hcross] at hx
  obtain ⟨hp,hq⟩:=Prod.mk.inj (Option.some.inj hx)
  have hjr : j=r.atPort:=by
    have hh:=congrArg encodePort hp
    rwa [encode_decode hj,encode_decode (seed_atPort_lt hrmem)] at hh
  have hpath:=run_live_path htr
  change Segments.Path _ d.phys t _ at hpath
  rw [he] at hpath
  exact ⟨r,hrmem,hjr.symm,hq.symm,d.returned_clean hc hclean,hpath⟩
end HyperbolicBugma.GlobalTransport

import CompactRunProjection
import CarrierPaths
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.ReadAudit
open HyperbolicBugma.CrossingTheorems HyperbolicBugma.FrameRuns HyperbolicBugma.FirstReturn HyperbolicBugma.LockTheorems
open HyperbolicBugma.RecursivePhysical HyperbolicBugma.Segments HyperbolicBugma.HaloTransport
set_option maxHeartbeats 1000000

theorem run_live_path {g : Geometry} {root : Game.State} {rev : Bool} {cut : Game.State→Bool}
    {v : FirstReturn.Vertex} {k : Nat} (h : CrossingTheorems.Run g root rev cut v k) :
    Segments.Path (actualLiveAction g) root (v.getD root) k := by
  induction h with
  | nil=>exact Segments.Path.nil _
  | @snoc v n d t rr hc hd hs ht h0 ih=>
    exact path_append ih (Segments.Path.cons ⟨⟨d,hd,ht⟩,h0⟩ (Segments.Path.nil _))

theorem returnSeed_cut {r t : Seed} {s : Game.State} (h:returnSeed r s=some t) :
    ∃ j,cutIndex s=some j := by
  cases hc:cutIndex s with
  | none=>simp [returnSeed,hc,bind,Option.bind] at h
  | some j=>exact ⟨j,rfl⟩

theorem clean_lock_lift {n : Nat} (hn : 3≤n) (d : TimerCutData n) (hc : d.clean) (hrev : d.rev=false)
    (ha : seedAllowed d.seed=true) :
    ∃ D : TimerCutData n,D.clean ∧ D.rev=false ∧
      RecursivePhysical.Edge d.abs D.abs (seedCost d.seed) ∧
      Segments.Path (actualLiveAction (timerInitialGeometry n)) d.phys D.phys (seedCost d.seed) := by
  have hcl:d.seed∈LockCheck.clean:=hc _ (by have:=d.hl;have:=d.hb;omega)
  have h:=List.all_eq_true.mp seed_logic_checked d.seed d.seed_mem
  simp only [seedLogicCheck,ha,if_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hmin:expectedMinima[slot d.seed]!≠1000000:=by rw [h.2];simp [seedCost];split <;> decide
  obtain ⟨s,r,hr,hne,hclean,hrun⟩:=compact_run_clean hcl hmin
  have hrmem:=clean_seed_mem hclean
  obtain ⟨j,hj⟩:=returnSeed_cut hr
  have hl:=returnSeed_logic hj hr
  have hne':j≠d.seed.atPort:=by rw [←hl.2.1];exact hne
  have hlogical:=seed_label_move d.seed_mem hj hr hne'
  have hrun':CrossingTheorems.Run compactGeometry d.root d.rev compactCut (some s) (seedCost d.seed) := by
    rw [d.root_forward hrev,hrev,←h.2];exact hrun
  obtain ⟨t,htr,hm⟩:=(d.all_runs hn).1 ((compact_normalized_run_iff d.seed_mem d.hroot d.b _).mp hrun')
  let D:=d.returned r hrmem
  have he:t=D.phys:=d.returned_exact hn hrmem (by rw [hl.1];exact hm)
  have hcross:=hlogical.2.2.1
  rw [show d.seed.atPort=d.j from d.hport] at hcross
  have hedge:=abstract_lock_edge (get:=d.get) (r:=r) d.hl d.hb d.hj (seed_atPort_lt hrmem) hcross
  have habs:RecursivePhysical.Edge d.abs D.abs (seedCost d.seed):=by
    simpa [D,TimerCutData.returned,TimerCutData.abs,TimerCutData.seed,seedCost,d.hport] using hedge
  have hpath:=run_live_path htr
  change Segments.Path _ d.phys t _ at hpath
  rw [he] at hpath
  exact ⟨D,d.returned_clean hc hclean,rfl,habs,hpath⟩
end HyperbolicBugma.GlobalTransport

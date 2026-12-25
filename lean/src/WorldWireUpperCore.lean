import ActionWireOfWorldWords
import WeakTimerBounds
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.HaloTransport HyperbolicBugma.Segments HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] timerBoard periodicAtlas pFrames

/-- The network exists independently of an expensive reachability
audit, because every actual compact normal port has an exact pose pair. -/
theorem actual_buildPeriodic_exists {n : Nat} (hn : 3≤n) :
    ∃ U,buildPeriodic n=some U := by
  obtain ⟨ps,hps,_⟩ := mapM_exists (fun (x,y)=>posesOf (periodicAtlas n) x y) (portPairsN n)
    (by
      intro x hx
      obtain ⟨l,hl,k,hk,rfl⟩ := portPairs_mem.mp hx
      have h:=compact_cut_posePair hn hl (by omega : k/4<2) (by omega : k%4<4)
      rw [show 4*(k/4)+k%4=k by omega] at h
      exact ⟨_,h⟩)
  obtain ⟨⟨go,hgo⟩,⟨ht,hht⟩⟩ := goal_index_exists n
  refine ⟨⟨periodicAtlas n,(ps.flatMap (fun (a,b)=>[a,b])).toArray,cutArray (periodicAtlas n).rows.size ps,(go,ht),baseArray (periodicAtlas n) go⟩,?_⟩
  unfold buildPeriodic
  simp only [hps,hgo,hht,bind,Option.bind,Pure.pure]

/-- Upper bound on the *actual* initialized game from the far smaller
independent world-word certificate; no BFS-reference check is used. -/
theorem actual_timer_upper_world {n : Nat} (hn : 3≤n) (hc : worldWireChecked=true) :
    ∃ s,initialTimerState n=some s ∧
    ∃ t k,t.status=1 ∧ Segments.Path (actualAction (timerInitialGeometry n)) s t k ∧ k≤23788*2^n := by
  obtain ⟨U,hU⟩:=actual_buildPeriodic_exists hn
  obtain ⟨e,eh,v,vh,hgoal,h⟩:=initial_goal_labels n
  let d:=initCutData n hn e eh v vh hgoal
  have hi:=initCutData_exact hn hgoal h
  have ha:=initCutData_abs hn hgoal
  have hc':=initCutData_clean hn hgoal
  have hs:CleanTimerRelation n d.phys (.live (left n)):=⟨d,rfl,ha.symm,hc',rfl⟩
  refine ⟨d.phys,hi,?_⟩
  obtain ⟨t,k,hwin,hp,hk⟩:=timer_upper hn
    (normal_wire_of_action_witness hn hU (action_wire_of_world_words hn hU hc))
    (normal_attack_all hn) hs
  exact ⟨t,k,hwin,hp,by omega⟩
end HyperbolicBugma.GlobalTransport

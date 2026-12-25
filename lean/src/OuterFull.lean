import OuterOrdinaryCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FastDistances HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit HyperbolicBugma.NearTransport
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
attribute [local irreducible] timerBoard timerInitialGeometry periodicAtlas pFrames compactIndex compactFrames stockList seeds

theorem TimerCutData.outer_continue {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hc : checkReference T=true) (hs : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    {s t : Game.State} {k : Nat}
    (P : First (usefulAction (timerInitialGeometry n)) (globalCut n) s t k)
    (hnc : ¬globalCut n s) (L : OuterLive D s) {i : Nat}
    (w : FastDistances.Walk (next U D.networkRoot) (special U) (4*L.p+L.h) i) :
    OuterResult D U t (i+k) := by
  have H:=project_outer_first_core (Live:=fun s=>OuterLive D s)
    (code:=fun {_} L=>4*L.p+L.h)
    (Stop:=fun u=>u=D.phys) (Win:=fun u=>u.status=1)
    (next:=next U D.networkRoot) (root:=special U) (terminal:=win U)
    (fun he=>by rw [he];exact Or.inl D.isGlobalCut)
    (fun h=>Or.inr h)
    (fun K hnc W h=>K.ordinaryStep D hn hT hU hc hs hDiag hExt hnc W h)
    P hnc L w
  rcases H with h|h|h
  · exact Or.inl ⟨D,h,rfl⟩
  · obtain ⟨K,W,cut⟩:=h
    exact K.endResult D hn hT hU hc hs cut W
  · exact Or.inr (Or.inr ⟨h.1,i+k,by omega,h.2⟩)

theorem TimerCutData.outer_initial_step {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hc : checkReference T=true) (hs : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    {u : Game.State} (Ht : transition (timerInitialGeometry n) D.phys (if D.rev then 0 else 2)=.ok (some u))
    (hu : u.status=0∨u.status=1) :
    (u=D.phys) ∨
    (∃ K : OuterLive D u,FastDistances.Walk (next U D.networkRoot) (special U) (4*K.p+K.h) 1) ∨
    (u.status=1 ∧ FastDistances.Walk (next U D.networkRoot) (special U) (win U) 1) := by
  let L:=OuterLive.initial D hn
  let d : Fin 4:=⟨if D.rev then 0 else 2,by cases D.rev <;> decide⟩
  have hcase:=D.outer_root_case hn hT hU hc hs hDiag hExt
  have hp:=L.pBound
  have hh:=L.carrier.headingBound
  have hroot:=D.real_port_pose hn hU
  change U.ports[D.networkRoot]! = 4*L.p+L.h at hroot
  have hd : d.val=(if D.networkRoot%2=0 then 2 else 0):=by
    dsimp [d,TimerCutData.networkRoot]
    cases D.rev <;> simp <;> omega
  rcases L.caseStep D hn d hcase Ht hu with h|h
  · obtain ⟨K,hpose⟩:=h
    by_cases he:4*K.p+K.h=U.ports[D.networkRoot]!
    · exact Or.inl (K.stutter hn hT hU he.symm)
    · have hm:=live_move_member hU hp hh d.isLt hpose
      rw [←hroot] at hm
      exact Or.inr (Or.inl ⟨K,FastDistances.Walk.cons (next_root_move hd hm) (FastDistances.Walk.nil _)⟩)
  · obtain ⟨hwin,td,hstep⟩:=h
    have hm:=winning_move_member hU D.hgoal hp hh d.isLt hstep
    rw [←hroot] at hm
    exact Or.inr (Or.inr ⟨hwin,FastDistances.Walk.cons (next_root_move hd hm) (FastDistances.Walk.nil _)⟩)

/-- All useful true outer visits project to the relaxed graph, including
the exact stutter case suppressed by the relaxed graph. -/
theorem weak_outer_sound {n : Nat} (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hc : checkReference T=true) (hs : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true) : WeakOuterTransportSound n U := by
  intro D t k hVisit hEnd hUseful
  obtain ⟨u,Ht,H⟩:=hVisit
  have hu:u.status=0∨u.status=1:=by
    rcases H with ⟨rfl,_⟩|⟨j,_,_,P⟩
    · exact hUseful
    · left
      cases P with
      | hit h _=>exact actual_source_live h.1
      | extend h _ _=>exact actual_source_live h.1
  have hStep:=D.outer_initial_step hn hT hU hc hs hDiag hExt Ht hu
  rcases H with ⟨rfl,rfl⟩|⟨j,rfl,hnc,P⟩
  · rcases hStep with H|H|H
    · exact Or.inl ⟨D,H,rfl⟩
    · obtain ⟨K,W⟩:=H
      exact K.endResult D hn hT hU hc hs hEnd W
    · exact Or.inr (Or.inr ⟨H.1,1,by omega,H.2⟩)
  · rcases hStep with H|H|H
    · exact False.elim (hnc (Or.inl (H.symm ▸ D.isGlobalCut)))
    · obtain ⟨K,W⟩:=H
      exact (D.outer_continue hn hT hU hc hs hDiag hExt P hnc K W).weaken (by omega)
    · exact False.elim (hnc (Or.inr H.1))

end HyperbolicBugma.GlobalTransport

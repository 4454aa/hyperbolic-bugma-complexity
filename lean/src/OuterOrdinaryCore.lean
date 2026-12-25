import OuterLiveCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FastDistances HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit HyperbolicBugma.NearTransport
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem OuterLive.ordinaryStep {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hc : checkReference T=true) (hs : singleReferenceChecked=true)
    (hDiag : periodicDirectionsChecked=true) (hExt : extendedPeriodicChecked=true)
    {s t : Game.State} (L : OuterLive D s) (hnc : ¬globalCut n s) {i : Nat}
    (w : FastDistances.Walk (next U D.networkRoot) (special U) (4*L.p+L.h) i)
    (ht : usefulAction (timerInitialGeometry n) s t) :
    (t=D.phys) ∨
    (∃ K : OuterLive D t, FastDistances.Walk (next U D.networkRoot) (special U) (4*K.p+K.h) (i+1)) ∨
    (t.status=1 ∧ FastDistances.Walk (next U D.networkRoot) (special U) (win U) (i+1)) := by
  obtain ⟨⟨d,hd,Ht⟩,hu⟩:=ht
  have hp:=L.pBound
  have hh:=L.carrier.headingBound
  have hindex : 4*L.p+L.h<special U:=by rw [periodic_special hU];omega
  have hcut:=global_network_cut hn hU (s:=s) (by rw [L.carrier.player];exact hp)
  have hcut' : U.cut[L.p]!.isSome=false:=by
    rw [L.carrier.player] at hcut
    have hnot : globalLiveCut n s≠true:=fun h=>hnc (Or.inl h)
    cases hB:globalLiveCut n s <;> simp_all
  have hcase:=D.outer_ordinary_case hn hT hU hc hs hDiag hExt hp hh hcut' w ⟨d,hd⟩
  rcases L.caseStep D hn ⟨d,hd⟩ hcase Ht hu with h|h
  · obtain ⟨K,hpose⟩:=h
    by_cases H : 4*K.p+K.h=U.ports[D.networkRoot]!
    · exact Or.inl (K.stutter hn hT hU H.symm)
    · have hm:=live_move_member hU hp hh hd hpose
      exact Or.inr (Or.inl ⟨K,walk_snoc_edge w (next_ordinary_move hindex
        (by rw [show (4*L.p+L.h)/4=L.p by omega];exact hcut') H hm)⟩)
  · obtain ⟨hwin,td,hstep⟩:=h
    have hm:=winning_move_member hU D.hgoal hp hh hd hstep
    have hroot:=D.real_port_pose hn hU
    have hP:compactIndex n D.l D.b D.c.p<(pFrames n).size := (OuterLive.initial D hn).pBound
    have hH:compactHeading n D.l D.b D.c.p D.c.h<4:=inverseGauge_lt _ _ _
    have hnwin:win U≠U.ports[D.networkRoot]!:=by
      change U.ports[D.networkRoot]! = _ at hroot
      rw [hroot];unfold win;rw [periodic_special hU];omega
    exact Or.inr (Or.inr ⟨hwin,walk_snoc_edge w (next_ordinary_move hindex
      (by rw [show (4*L.p+L.h)/4=L.p by omega];exact hcut') hnwin hm)⟩)

end HyperbolicBugma.GlobalTransport

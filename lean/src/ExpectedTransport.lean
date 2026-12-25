import GeneralReference
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances

theorem reference_expected {T : Network} (hcheck : checkReference T=true) {r : Nat} (hr : r<64)
    (a : Trip) : a∈result T r (table T r) ↔ a∈expected ∧ a.src=r := by
  have h:=(root_window_test hcheck hr).2
  rw [sameTrip_members h a,List.mem_filter]
  simp only [beq_iff_eq]

theorem reference_port_exact {T : Network} (hcheck : checkReference T=true)
    {r j c : Nat} (hr : r<64)
    (h : (⟨r,some j,c⟩:Trip)∈expected) :
    FastDistances.Walk (next T r) (special T) T.ports[j]! c ∧
      ∀ d,FastDistances.Walk (next T r) (special T) T.ports[j]! d→c≤d := by
  have htrip:=(reference_expected hcheck hr _).mpr ⟨h,rfl⟩
  obtain ⟨_,a,ha,hc⟩:=result_port_iff.mp htrip
  obtain ⟨i,hi,hck,hs,hw⟩:=root_window_group (root_window_test hcheck hr).1
  simpa only [hc] using exact_distance hck ha

theorem reference_port_reachable {T : Network} (hcheck : checkReference T=true)
    {r j d : Nat} (hr : r<64) (hj : j<T.ports.size)
    (w : FastDistances.Walk (next T r) (special T) T.ports[j]! d) :
    ∃ c,c≤d ∧ (⟨r,some j,c⟩:Trip)∈expected := by
  obtain ⟨i,hi,hck,hs,hw⟩:=root_window_group (root_window_test hcheck hr).1
  have hroot:=checked_present_root hck
  obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp hroot
  have hcc := hck
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hcc
  rw [hcc.1] at ha
  have ha0:a=⟨0,special T⟩ := (Option.some.inj ha).symm
  subst a
  obtain ⟨b,hb,hbound⟩:=walk_bound hck w hcc.1
  exact ⟨b.cost,by simpa using hbound,(reference_expected hcheck hr _).mp
     (result_port_iff.mpr ⟨hj,b,hb,rfl⟩) |>.1⟩

theorem reference_win_exact {T : Network} (hcheck : checkReference T=true)
    {r c : Nat} (hr : r<64)
    (h : (⟨r,none,c⟩:Trip)∈expected) :
    FastDistances.Walk (next T r) (special T) (win T) c ∧
      ∀ d,FastDistances.Walk (next T r) (special T) (win T) d→c≤d := by
  have htrip:=(reference_expected hcheck hr _).mpr ⟨h,rfl⟩
  obtain ⟨a,ha,hc⟩:=result_win_iff.mp htrip
  obtain ⟨i,hi,hck,hs,hw⟩:=root_window_group (root_window_test hcheck hr).1
  simpa only [hc] using exact_distance hck ha

theorem all_walks_to_win {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r d : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2) :
    let rep:=rootRep n l k
    let root:=2*(8*rep.layer+k)+r
    FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) (win U) d ↔
      FastDistances.Walk (next T root) (special T) (win T) d := by
  dsimp only
  let rep:=rootRep n l k
  have g:=rootRep_geometry hn hl (k:=k)
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  have h := periodic_walk_chart hT hU hn g.2.1 g.1 hk hr g.2.2.1
      hready.1 hready.2 (v:=win T) (Or.inr (Or.inl rfl)) d
  rw [networkMap_win,g.2.2.2] at h
  exact h

theorem arbitrary_transport_witness_and_bound {n : Nat} {T U : Network}
    (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hcheck : checkReference T=true) (hsingle : singleReferenceChecked=true)
    (hn : 3≤n) {l k r a k' r' c : Nat}
    (hl : l<n) (hk : k<8) (hr : r<2) (ha : a<4) (hk' : k'<8) (hr' : r'<2)
    (hallow : (rootRep n l k).kind.allowedLayer a)
    (htrip : (⟨2*(8*(rootRep n l k).layer+k)+r,some (2*(8*a+k')+r'),c⟩:Trip)∈expected) :
    let b := (rootRep n l k).kind.layerImage n a
    FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) U.ports[2*(8*b+k')+r']! c ∧
    ∀ d,FastDistances.Walk (next U (2*(8*l+k)+r)) (special U) U.ports[2*(8*b+k')+r']! d→c≤d := by
  dsimp only
  let rep:=rootRep n l k
  have g:=rootRep_geometry hn hl (k:=k)
  have hready:=all_root_ready hT hcheck hsingle hn hl hk hr
  have hroot : 2*(8*rep.layer+k)+r<64 := by
    have h0 : rep.layer<4 := g.1
    omega
  have ht:=(reference_expected hcheck hroot _).mpr ⟨htrip,rfl⟩
  have h := periodic_port_distance hT hU hn g.2.1 g.1 hk hr g.2.2.1 ha hk' hr' hallow hready.1 hready.2 ht
  rw [g.2.2.2] at h
  exact h

end HyperbolicBugma.GlobalTransport

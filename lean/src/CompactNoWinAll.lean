import CompactStrictAll
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.MirrorPorts HyperbolicBugma.WallPortNorm
open HyperbolicBugma.LockCheck HyperbolicBugma.GlobalTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem shared_next_ok {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : sharedAudit D Q R g cut roots=true) (hr : (root,rev)∈roots)
    {v : Vertex} {n : Nat} (run : Run g root rev cut v n) :
    ∃ vs,CrossingTheorems.next g root rev cut v=.ok vs := by
  unfold sharedAudit at ha
  cases hg : generateShared g cut roots with
  | error e=>simp [hg] at ha
  | ok xs=>
    have hcheck : sharedCheck D Q R g cut roots xs=true := by simpa [hg] using ha
    have hh:=shared_reachable hcheck hr run
    simp only [sharedCheck,Bool.and_eq_true] at hcheck
    rcases hh with hv|hv
    · subst v
      have hk:=List.all_eq_true.mp hcheck.1 (root,rev) hr
      simp only [sharedRootOK,Bool.and_eq_true] at hk
      cases hn:CrossingTheorems.next g root rev cut none with
      | error e=>simp [hn] at hk
      | ok vs=>exact ⟨vs,rfl⟩
    · cases v with
      | none=>
        have hk:=List.all_eq_true.mp hcheck.2 none hv
        simp [sharedBodyOK] at hk
      | some s=>
        have hk:=List.all_eq_true.mp hcheck.2 (some s) hv
        simp only [sharedBodyOK,Bool.and_eq_true] at hk
        cases hn:CrossingTheorems.next g emptyRoot false cut (some s) with
        | error e=>simp [hn] at hk
        | ok vs=>exact ⟨vs,(next_some_indep g root emptyRoot s rev false cut).trans hn⟩

theorem shared_noWin {D : Nat→Nat→Bool} {Q : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : sharedAudit D Q R g cut roots=true) (hr : (root,rev)∈roots)
    {v : Vertex} {n d : Nat} (run : Run g root rev cut v n)
    (hcut : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false)
    {t : State} (ht : transition g (v.getD root) d=.ok (some t)) :
    t.status=0∨t.status=2 := by
  obtain ⟨vs,hvs⟩:=shared_next_ok ha hr run
  unfold CrossingTheorems.next at hvs
  simp [hcut] at hvs
  have hd' : d∈([0,1,2,3]:List Nat) := by simp; omega
  obtain ⟨ys,hy⟩:=collect_success hvs hd'
  exact action_no_win hy hskip ht

theorem pairShared_mirror_noWin {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    (hc : CutInvariant cut) {v : Vertex} {n d : Nat} (run : Run gm (mirrorState root) rev cut v n)
    (hcut : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false)
    {t : State} (ht : transition gm (v.getD (mirrorState root)) d=.ok (some t)) :
    t.status=0∨t.status=2 := by
  obtain ⟨w,hw,hrun⟩:=pairShared_reflect ha hr hc run
  have hcu : w.any cut=false := by rw [←mirrorCut_any hc,hw]; exact hcut
  let e:=mirrorAction d
  have he4 : e<4 := mirrorAction_lt d
  have hed : mirrorAction e=d := mirrorAction_involutive hd
  have hs : (w.isNone && e==(if rev then 0 else 2))=false := by
    rw [←mirror_skip_eq rev w he4,hw,hed]
    exact hskip
  have hq:=pairShared_action ha hr hrun hcu he4 hs
  rw [←mirror_getD root w,hw,hed,ht] at hq
  cases hq' : transition g (w.getD root) e with
  | error err=>simp [hq',mirrorResult] at hq
  | ok ans=>cases ans with
    | none=>simp [hq',mirrorResult,mirrorVertex] at hq
    | some a=>
      have hmir : mirrorState a=t := by simpa [hq',mirrorResult,mirrorVertex] using hq.symm
      have hh:=shared_noWin (pairShared_normal ha) hr hrun hcu he4 hs hq'
      rw [←hmir]
      exact hh

theorem compact_normal_noWin {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s)
    {v : Vertex} {k d : Nat} (run : Run (normGeometry compactGeometry) s rev compactCut v k)
    (hcu : v.any compactCut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false)
    {t : State} (ht : transition (normGeometry compactGeometry) (v.getD s) d=.ok (some t)) :
    t.status=0∨t.status=2 := by
  obtain ⟨i,hi,hm⟩:=compactBatch_cover hr
  exact shared_noWin (pairShared_normal (compactStrictAll i hi)) (compactRootCases_mem hm hs) run hcu hd hskip ht

theorem compact_mirror_noWin {r : Seed} {rev : Bool} {s : State}
    (hr : r∈seeds) (hs : compactTwinRoot r rev=some s)
    {v : Vertex} {k d : Nat} (run : Run (normGeometry mirroredCompactGeometry) (mirrorState s) rev compactCut v k)
    (hcu : v.any compactCut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false)
    {t : State} (ht : transition (normGeometry mirroredCompactGeometry) (v.getD (mirrorState s)) d=.ok (some t)) :
    t.status=0∨t.status=2 := by
  obtain ⟨i,hi,hm⟩:=compactBatch_cover hr
  exact pairShared_mirror_noWin (compactStrictAll i hi) (compactRootCases_mem hm hs) compactCut_mirror run hcu hd hskip ht

end HyperbolicBugma.ReadAudit

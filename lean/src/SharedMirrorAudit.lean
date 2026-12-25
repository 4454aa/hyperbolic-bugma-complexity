import SharedRootAudit
import MirrorCompactDefs
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.FastAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.MirrorPorts

/-- Check reflection on the actual production transition, and independently
check all consumed mirrored queries. No equality of final states is used
to infer equality of internal read footprints. -/
def pairMirrorVertex (D' : Nat→Nat→Bool) (Q' : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g gm : Geometry) (root : State) (rev : Bool) (cut : State→Bool) (v : Vertex) : Bool :=
  (if v.any cut then true else (List.range 4).all (fun d=>
    if v.isNone && d==(if rev then 0 else 2) then true
    else resultEqual (transition gm (mirrorState (v.getD root)) (mirrorAction d))
      (mirrorResult (transition g (v.getD root) d)))) &&
  combinedVertex D' Q' R gm (mirrorState root) rev cut (mirrorVertex v)

theorem pairMirror_some_indep (D' : Nat→Nat→Bool) (Q' : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g gm : Geometry) (root other s : State) (rev rev' : Bool) (cut : State→Bool) :
    pairMirrorVertex D' Q' R g gm root rev cut (some s)=
      pairMirrorVertex D' Q' R g gm other rev' cut (some s) := rfl

def pairSharedCheck (D D' : Nat→Nat→Bool) (Q Q' : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g gm : Geometry) (cut : State→Bool) (roots : List RootCase) (xs : Array Vertex) : Bool :=
  sharedCheck D Q R g cut roots xs &&
  roots.all (fun r=>pairMirrorVertex D' Q' R g gm r.1 r.2 cut none) &&
  xs.toList.all (pairMirrorVertex D' Q' R g gm emptyRoot false cut)

def pairSharedAudit (D D' : Nat→Nat→Bool) (Q Q' : Nat→Nat→Nat→Nat→Bool) (R : Nat→Bool)
    (g gm : Geometry) (cut : State→Bool) (roots : List RootCase) : Bool :=
  match generateShared g cut roots with
  | .error _=>false
  | .ok xs=>pairSharedCheck D D' Q Q' R g gm cut roots xs

theorem pairShared_normal {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) :
    sharedAudit D Q R g cut roots=true := by
  unfold pairSharedAudit sharedAudit at *
  cases hg : generateShared g cut roots with
  | error e=>simp [hg] at ha
  | ok xs=>
    simp only [hg,pairSharedCheck,Bool.and_eq_true] at ha
    exact ha.1.1

theorem pairShared_vertex {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    {v : Vertex} {n : Nat} (run : Run g root rev cut v n) :
    pairMirrorVertex D' Q' R g gm root rev cut v=true := by
  unfold pairSharedAudit at ha
  cases hg : generateShared g cut roots with
  | error e=>simp [hg] at ha
  | ok xs=>
    simp only [hg,pairSharedCheck,Bool.and_eq_true] at ha
    have hreach:=shared_reachable ha.1.1 hr run
    rcases hreach with hv|hv
    · subst v
      exact List.all_eq_true.mp ha.1.2 (root,rev) hr
    · cases v with
      | none=>exact List.all_eq_true.mp ha.1.2 (root,rev) hr
      | some s=>
        have hh:=List.all_eq_true.mp ha.2 (some s) hv
        exact (pairMirror_some_indep D' Q' R g gm root emptyRoot s rev false cut).trans hh

theorem pairShared_action {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    {v : Vertex} {n d : Nat} (run : Run g root rev cut v n)
    (hc : v.any cut=false) (hd : d<4) (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    transition gm (mirrorState (v.getD root)) (mirrorAction d)=mirrorResult (transition g (v.getD root) d) := by
  have h:=pairShared_vertex ha hr run
  simp only [pairMirrorVertex,Bool.and_eq_true,hc,Bool.false_eq_true,if_false] at h
  have h0:=List.all_eq_true.mp h.1 d (List.mem_range.mpr hd)
  have hskip' : ¬(v.isNone=true ∧ (d==(if rev then 0 else 2))=true) := by
    intro h; have hh : (v.isNone && (d==(if rev then 0 else 2)))=true := by rw [h.1,h.2]; rfl
    rw [hskip] at hh; contradiction
  simp only [hskip',if_false] at h0
  exact resultEqual_sound h0

/-- The length and endpoint of every actual first-return path are preserved
under the separately validated reflected production transitions. -/
theorem pairShared_lift {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    (hc : CutInvariant cut) {v : Vertex} {n : Nat} (run : Run g root rev cut v n) :
    Run gm (mirrorState root) rev cut (mirrorVertex v) n := by
  induction run with
  | nil=>exact Run.nil
  | @snoc v n d t rr hcu hd hskip he ht ih=>
    have hh:=pairShared_action ha hr rr hcu hd hskip
    rw [he] at hh
    have hcut : (mirrorVertex v).any cut=false := (mirrorCut_any hc v).trans hcu
    have hsk : ((mirrorVertex v).isNone && mirrorAction d==(if rev then 0 else 2))=false :=
      (mirror_skip_eq rev v hd).trans hskip
    have he' : transition gm ((mirrorVertex v).getD (mirrorState root)) (mirrorAction d)=.ok (some (mirrorState t)) := by
      rw [mirror_getD]
      exact hh
    exact Run.snoc ih hcut (mirrorAction_lt d) hsk he' ht

theorem pairShared_reflect {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    (hc : CutInvariant cut) {v : Vertex} {n : Nat} (run : Run gm (mirrorState root) rev cut v n) :
    ∃ w,mirrorVertex w=v ∧ Run g root rev cut w n := by
  induction run with
  | nil=>exact ⟨none,rfl,Run.nil⟩
  | @snoc v n d t rr hv hd hs he ht ih=>
    obtain ⟨w,hw,hrr⟩:=ih
    have hcu : w.any cut=false := by rw [←mirrorCut_any hc,hw]; exact hv
    let e:=mirrorAction d
    have he4 : e<4 := mirrorAction_lt d
    have hed : mirrorAction e=d := mirrorAction_involutive hd
    have hskip : (w.isNone && e==(if rev then 0 else 2))=false := by
      rw [←mirror_skip_eq rev w he4,hw,hed]
      exact hs
    have hq:=pairShared_action ha hr hrr hcu he4 hskip
    rw [←mirror_getD root w,hw,hed,he] at hq
    cases hq' : transition g (w.getD root) e with
    | error err=>simp [hq',mirrorResult] at hq
    | ok ans=>cases ans with
      | none=>simp [hq',mirrorResult,mirrorVertex] at hq
      | some a=>
        have hmir : mirrorState a=t := by simpa [hq',mirrorResult,mirrorVertex] using hq.symm
        have hsta : a.status=0 := by rw [←hmir] at ht; exact ht
        exact ⟨some a,by simp [mirrorVertex,hmir],Run.snoc hrr hcu he4 hskip hq' hsta⟩

theorem pairShared_mirror_certified {D D' : Nat→Nat→Bool} {Q Q' : Nat→Nat→Nat→Nat→Bool} {R : Nat→Bool}
    {g gm : Geometry} {root : State} {rev : Bool} {cut : State→Bool} {roots : List RootCase}
    (ha : pairSharedAudit D D' Q Q' R g gm cut roots=true) (hr : (root,rev)∈roots)
    (hc : CutInvariant cut) : CertifiedActions D' Q' R gm (mirrorState root) rev cut := by
  intro v n d run hcu hd hskip
  obtain ⟨w,hw,hrr⟩:=pairShared_reflect ha hr hc run
  have hh:=pairShared_vertex ha hr hrr
  simp only [pairMirrorVertex,Bool.and_eq_true] at hh
  rw [hw] at hh
  exact combinedVertex_action hh.2 hcu hd hskip
end HyperbolicBugma.ReadAudit

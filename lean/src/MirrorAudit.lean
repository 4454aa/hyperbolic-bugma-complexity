import MirrorTemplate
namespace HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.Game HyperbolicBugma.MirrorPorts
open HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems HyperbolicBugma.FastAudit

def resultEqual (a b : Except String (Option State)) : Bool :=
  match a,b with
  | .error e,.error e'=>e==e'
  | .ok u,.ok v=>decide (u=v)
  | _,_=>false

theorem resultEqual_sound {a b : Except String (Option State)} (h : resultEqual a b=true) : a=b := by
  cases a <;> cases b <;> simp [resultEqual,beq_iff_eq] at h ⊢
  all_goals assumption

def mirrorCheckAction (g : Geometry) (s : State) (d : Nat) : Bool :=
  resultEqual (transition (mirrorGeometry g) (mirrorState s) (mirrorAction d)) (mirrorResult (transition g s d))

def mirrorCheckVertex (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool)
    (v : Vertex) : Bool :=
  if v.any cut then true else
    (List.range 4).all (fun d=>
      if v.isNone && d==(if rev then 0 else 2) then true
      else mirrorCheckAction g (v.getD root) d)

def mirrorAudit (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (CrossingTheorems.next g root rev cut) (mirrorCheckVertex g root rev cut)

theorem mirrorAudited_action {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Vertex} {n d : Nat} (ha : mirrorAudit g root rev cut=true)
    (hr : Run g root rev cut v n) (hcut : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    transition (mirrorGeometry g) (mirrorState (v.getD root)) (mirrorAction d) =
      mirrorResult (transition g (v.getD root) d) := by
  have h:=auditedFast_run ha hr
  simp only [mirrorCheckVertex,hcut,Bool.false_eq_true,if_false] at h
  have h' := List.all_eq_true.mp h d (List.mem_range.mpr hd)
  exact resultEqual_sound (by simpa [hskip,mirrorCheckAction] using h')

def CutInvariant (cut : State→Bool) : Prop := ∀ s,cut (mirrorState s)=cut s

theorem mirrorCut_any {cut : State→Bool} (hc : CutInvariant cut) (v : Vertex) :
    (mirrorVertex v).any cut=v.any cut := by
  cases v with
  | none=>rfl
  | some s=>exact hc s

theorem mirror_getD (root : State) (v : Vertex) :
    (mirrorVertex v).getD (mirrorState root)=mirrorState (v.getD root) := by cases v <;> rfl

theorem mirror_none (v : Vertex) : (mirrorVertex v).isNone=v.isNone := by cases v <;> rfl

theorem mirror_skip_eq (rev : Bool) (v : Vertex) {d : Nat} (hd : d<4) :
    ((mirrorVertex v).isNone && mirrorAction d==(if rev then 0 else 2)) =
      (v.isNone && d==(if rev then 0 else 2)) := by
  rw [mirror_none]
  have h : d=0∨d=1∨d=2∨d=3 := by omega
  rcases h with h|h|h|h <;> subst d <;> cases rev <;> rfl

/-- A native checked mirrored template realizes every original first-return
    input with exactly the same action count. It does not assume that
    the reflected transition is mathematically correct: that fact is
    checked on the finite actual closure. -/
theorem mirrorRun_lift {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (hc : CutInvariant cut) (ha : mirrorAudit g root rev cut=true)
    {v : Vertex} {n : Nat} (hr : Run g root rev cut v n) :
    Run (mirrorGeometry g) (mirrorState root) rev cut (mirrorVertex v) n := by
  induction hr with
  | nil=>exact Run.nil
  | @snoc v n d t hr hcu hd hskip he ht ih =>
    have hh:=mirrorAudited_action ha hr hcu hd hskip
    rw [he] at hh
    have hcut : (mirrorVertex v).any cut=false := (mirrorCut_any hc v).trans hcu
    have hsk : ((mirrorVertex v).isNone && mirrorAction d==(if rev then 0 else 2))=false :=
      (mirror_skip_eq rev v hd).trans hskip
    have he' : transition (mirrorGeometry g) ((mirrorVertex v).getD (mirrorState root)) (mirrorAction d)=.ok (some (mirrorState t)) := by
      rw [mirror_getD]
      exact hh
    exact Run.snoc ih hcut (mirrorAction_lt d) hsk he' ht

/-- The reverse direction is equally important: every actual path in the
    mirror is the image of an original path, since each reachable
    original prefix has all admissible inputs checked. -/
theorem mirrorRun_reflect {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (hc : CutInvariant cut) (ha : mirrorAudit g root rev cut=true)
    {v : Vertex} {n : Nat} (hr : Run (mirrorGeometry g) (mirrorState root) rev cut v n) :
    ∃ w,mirrorVertex w=v ∧ Run g root rev cut w n := by
  induction hr with
  | nil=>exact ⟨none,rfl,Run.nil⟩
  | @snoc v n d t r hv hd hs he ht ih =>
    obtain ⟨w,hw,hr⟩:=ih
    have hcu : w.any cut=false := by rw [← mirrorCut_any hc,hw]; exact hv
    let e := mirrorAction d
    have he4 : e<4 := mirrorAction_lt d
    have hed : mirrorAction e=d := mirrorAction_involutive hd
    have hskip : (w.isNone && e==(if rev then 0 else 2))=false := by
      rw [← mirror_skip_eq rev w he4,hw,hed]
      exact hs
    have hq:=mirrorAudited_action ha hr hcu he4 hskip
    rw [← mirror_getD root w,hw,hed,he] at hq
    cases ha' : transition g (w.getD root) e with
    | error err=>simp [ha',mirrorResult] at hq
    | ok ans =>
      cases ans with
      | none=>simp [ha',mirrorResult,mirrorVertex] at hq
      | some a=>
        have hmir : mirrorState a=t := by simpa [ha',mirrorResult,mirrorVertex] using hq.symm
        have hsta : a.status=0 := by rw [← hmir] at ht; exact ht
        exact ⟨some a,by simp [mirrorVertex,hmir],Run.snoc hr hcu he4 hskip ha' hsta⟩

theorem mirrorRun_iff {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    (hc : CutInvariant cut) (ha : mirrorAudit g root rev cut=true)
    {v : Vertex} {n : Nat} :
    Run g root rev cut v n ↔ Run (mirrorGeometry g) (mirrorState root) rev cut (mirrorVertex v) n := by
  constructor
  · exact mirrorRun_lift hc ha
  · intro hh
    obtain ⟨w,hw,hr⟩:=mirrorRun_reflect hc ha hh
    rw [mirrorVertex_inj hw] at hr
    exact hr

end HyperbolicBugma.MirrorTemplate

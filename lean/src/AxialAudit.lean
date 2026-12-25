import DirectionalReadAudit
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.SweepFrame
open HyperbolicBugma.OutsideTransition HyperbolicBugma.FinishFrame
open HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems HyperbolicBugma.FastAudit

/-- In an axial backward carry, the old heart's backward neighbor is
the corresponding new forward target. The equality is essential when
different local cells use different heading offsets. Check only the
iterations actually performing an axial contact. -/
def axialEntryCheck (g : Geometry) (d k : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (r : CarryAcc) : Bool :=
  if d != 2 then true else
  match targets[k]? with
  | none=>true
  | some (b,_)=>
    let a:=(stack[k]?.getD default).fst
    let ah:=(stack[k]?.getD default).snd.fst
    let id:=(stack[k]?.getD default).snd.snd
    if carryGuard r a ah id then true
    else
      match step g a ((ah+2)%4) with
      | none=>false
      | some (q,_)=>q==b

def axialLoopCheck (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) :
    List Nat→CarryAcc→Bool
  | [],_=>true
  | k::ks,r=>
    axialEntryCheck g d k stack targets r &&
    match carryEntry g p port h d stack targets k r with
    | .error _=>false
    | .ok (.done _)=>true
    | .ok (.yield u)=>axialLoopCheck g p port h d stack targets ks u

def axialTailCheck (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  if d != 2 || s.cells[q]!.id != 0 then true else
    let nh:=(td+4-d)%4
    let t:=afterMove p q nh s
    axialLoopCheck g p ((h+d)%4) h d stack (ray g q nh) (List.range' 0 stack.length) ⟨[],t⟩

def axialActionCheck (g : Geometry) (s : State) (d : Nat) : Bool :=
  if s.status != 0 || d≥4 || d != 2 then true else
    match step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>true
    | some (q,td)=>
      match beginPush g s q td with
      | none=>true
      | some t=>axialTailCheck g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

def axialVertexCheck (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) (v : Vertex) : Bool :=
  if v.any cut then true else
    (List.range 4).all fun d=>
      if v.isNone && d==(if rev then 0 else 2) then true
      else axialActionCheck g (v.getD root) d

def axialAudit (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (CrossingTheorems.next g root rev cut) (axialVertexCheck g root rev cut)

theorem axialEntry_sound {g : Geometry} {k : Nat}
    {stack : List (Nat×Nat×Nat)} {targets : List (Nat×Nat)} {r : CarryAcc}
    {a ah id b bh q td : Nat}
    (hc : axialEntryCheck g 2 k stack targets r=true)
    (hs : stack[k]?=some (a,ah,id)) (ht : targets[k]?=some (b,bh))
    (hg : ¬carryGuard r a ah id) (he : step g a ((ah+2)%4)=some (q,td)) : q=b := by
  simp [axialEntryCheck,hs,ht,hg,he] at hc
  exact hc

theorem axialAudited_action {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Vertex} {n d : Nat} (ha : axialAudit g root rev cut=true)
    (hr : Run g root rev cut v n) (hn : v.any cut=false) (hd : d<4)
    (hs : (v.isNone && d==(if rev then 0 else 2))=false) :
    axialActionCheck g (v.getD root) d=true := by
  have h:=auditedFast_run ha hr
  simp only [axialVertexCheck,hn,Bool.false_eq_true,if_false] at h
  exact by simpa [hs] using List.all_eq_true.mp h d (List.mem_range.mpr hd)

end HyperbolicBugma.ReadAudit

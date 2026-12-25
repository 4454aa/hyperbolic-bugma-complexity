import GuardedPush
import GuardedRay
import OutsideTransition
import GuardStepAudit
import CrossingTheorems
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.SweepFrame
open HyperbolicBugma.OutsideTransition HyperbolicBugma.FinishFrame
open HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems

def eventRead (R : Nat→Bool) (g : Geometry) (s : State) (a : Nat) (ev : Event) : Bool :=
  match ev.cell with
  | none=>true
  | some q=>
    R q && canonical s.cells[q]! &&
    if q==a || s.cells[q]!.id==0 || !heart s.cells[q]!.id then true
    else match ev.port with
      | none=>true
      | some d=>pushReadCheck R g s (some a) (g.rows.size+1) q d

def groupsRead (R : Nat→Bool) (g : Geometry) (a : Nat) :
    List (List Event)→SweepAcc→Bool
  | [],_=>true
  | group::gs,r=>
    group.all (eventRead R g r.snd.snd.snd a) &&
    match sweepEntry g a group r with
    | .done _=>true
    | .yield u=>groupsRead R g a gs u

def carryEntryRead (R : Nat→Bool) (g : Geometry) (p port h d k : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (r : CarryAcc) : Bool :=
  match targets[k]? with
  | none=>true
  | some (b,bh)=>
    let a := (stack[k]?.getD default).fst
    let ah := (stack[k]?.getD default).snd.fst
    let id := (stack[k]?.getD default).snd.snd
    R a && R b && canonical r.snd.cells[a]! && canonical r.snd.cells[b]! &&
      if (a∈r.fst ∨ r.snd.cells[a]!.id≠id) ∨ r.snd.cells[a]!.h≠ah then true
      else if d==2 then
        match step g a ((ah+2)%4) with
        | none=>false
        | some (_,td)=>groupsRead R g a (eventGroups [⟨some a,none,0,0⟩,⟨some b,some td,1,1⟩]) ⟨none,[],[],r.snd⟩
      else if d==1 || d==3 then
        match g.sweep p port h (k+1) with
        | none=>false
        | some es=>groupsRead R g a (eventGroups es) ⟨none,[],[],r.snd⟩
      else false

def carryReads (R : Nat→Bool) (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) :
    List Nat→CarryAcc→Bool
  | [],_=>true
  | k::ks,r=>
    carryEntryRead R g p port h d k stack targets r &&
    match carryEntry g p port h d stack targets k r with
    | .error _=>false
    | .ok (.done _)=>true
    | .ok (.yield u)=>carryReads R g p port h d stack targets ks u

def finishReads (R : Nat→Bool) (g : Geometry) (s : State) : Bool :=
  topScanCheck R g s s.player && finishCheck R g s

def tailReads (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  if enemy s.cells[q]!.id then
    let t:=damage g s q
    topScanCheck R g s q &&
      if s.cells[q]!.id==11 then topScanCheck R g t p && finishReads R g (damage g t p)
      else finishReads R g t
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t:={write (clear s p) q 1 nh with player:=q}
    if d==0 then finishReads R g t
    else
      let targets:=ray g q nh
      let ks:=List.range' 0 stack.length
      let r : CarryAcc := ⟨[],t⟩
      rayPrefixCheck R g stack.length q nh &&
      carryReads R g p ((h+d)%4) h d stack targets ks r &&
      match carryLoop g p ((h+d)%4) h d stack targets ks r with
      | .error _=>false
      | .ok v=>finishReads R g v.snd
  else true

def actionReads (R : Nat→Bool) (g : Geometry) (s : State) (d : Nat) : Bool :=
  if s.status != 0 || d≥4 then true
  else topScanCheck R g s s.player &&
    match step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>true
    | some (q,td)=>
      pushReadCheck R g s none (g.rows.size+1) q td &&
      match beginPush g s q td with
      | none=>true
      | some t=>tailReads R g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

def labelReads (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool)
    (cut : State→Bool) (a : Label) : Bool :=
  if a.vertex.any cut then true else
    (List.range 4).all (fun d=>
      if a.vertex.isNone && d==(if rev then 0 else 2) then true
      else actionReads R g (a.vertex.getD root) d)

def auditReads (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool)
    (cut : State→Bool) : Bool :=
  let out:=CrossingTheorems.next g root rev cut
  match generate out with
  | .error _=>false
  | .ok ls=>checkRoot ls && closed out ls && ls.all (labelReads R g root rev cut)

theorem audited_reads {R : Nat→Bool} {g : Geometry} {root : State}
    {rev : Bool} {cut : State→Bool} (ha : auditReads R g root rev cut=true)
    {v : Vertex} {n d : Nat} (run : Run g root rev cut v n)
    (hcut : v.any cut=false) (hd : d<4)
    (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionReads R g (v.getD root) d=true := by
  unfold auditReads at ha
  cases he : generate (CrossingTheorems.next g root rev cut) with
  | error e=>simp [he] at ha
  | ok ls=>
    simp only [he,Bool.and_eq_true] at ha
    have hr : lookup ls none=some ⟨none,0,none⟩ := of_decide_eq_true ha.1.1
    have w := run_to_walk ha.1.2 ha.1.1 run
    obtain ⟨a,hlook,_⟩ := walk_bound ha.1.2 w hr
    obtain ⟨hm,hv⟩ := lookup_mem hlook
    have hh := List.all_eq_true.mp ha.2 a hm
    simp only [labelReads,hv,hcut,Bool.false_eq_true,if_false] at hh
    have hn := List.all_eq_true.mp hh d (List.mem_range.mpr hd)
    simpa [hskip] using hn

end HyperbolicBugma.ReadAudit

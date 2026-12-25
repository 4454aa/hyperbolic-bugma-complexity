import DirectionalReadPrimitives
import FastAudit
import GuardedCarryLoopLocal
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan HyperbolicBugma.GuardedPush
open HyperbolicBugma.TransitionFrame HyperbolicBugma.SweepFrame
open HyperbolicBugma.OutsideTransition HyperbolicBugma.FinishFrame
open HyperbolicBugma.FirstReturn HyperbolicBugma.CrossingTheorems HyperbolicBugma.FastAudit

/-- The exact local direction queries need not cover all neighboring
    directions at a cut. Such unused neighbors can be opened by the
    globally connecting corridor. -/
def eventReadD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (a : Nat) (ev : Event) : Bool :=
  match ev.cell with
  | none=>true
  | some q=>
    R q && canonical s.cells[q]! &&
    match ev.port with
    | none=>true
    | some d=>pushReadD D R g s (some a) (g.rows.size+1) q d

def groupsReadD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (a : Nat) :
    List (List Event)→SweepAcc→Bool
  | [],_=>true
  | group::gs,r=>
    group.all (eventReadD D R g r.snd.snd.snd a) &&
    match sweepEntry g a group r with
    | .done _=>true
    | .yield u=>groupsReadD D R g a gs u

def completeReadD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (a b bh id : Nat)
    (r : CarryAcc) (es : List Event) : Bool :=
  R a && R b && groupsReadD D R g a (eventGroups es) ⟨none,[],[],r.snd⟩ &&
  match sweepApply g r.snd a b es with
  | none=>true
  | some (trial,_)=>let s:=clear (write trial b id bh) a
                   directionTopScanCheck D R g s s.player

/-- SweepQ certifies the complete exact contact-address lookup of the
    particular consumed sweep row. Axial motions instead use D. -/
def entryReadD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (p port h d k : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) (r : CarryAcc) : Bool :=
  match targets[k]? with
  | none=>true
  | some (b,bh)=>
    let a:=(stack[k]?.getD default).fst
    let ah:=(stack[k]?.getD default).snd.fst
    let id:=(stack[k]?.getD default).snd.snd
    R a && canonical r.snd.cells[a]! &&
      if carryGuard r a ah id then true
      else if d==2 then
        D a ((ah+2)%4) &&
        match step g a ((ah+2)%4) with
        | none=>false
        | some (_,td)=>completeReadD D R g a b bh id r (axialEvents a b td)
      else SweepQ p port h (k+1) &&
        match g.sweep p port h (k+1) with
        | none=>false
        | some es=>completeReadD D R g a b bh id r es

def carryReadD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (p port h d : Nat)
    (stack : List (Nat×Nat×Nat)) (targets : List (Nat×Nat)) :
    List Nat→CarryAcc→Bool
  | [],_=>true
  | k::ks,r=>
    entryReadD D SweepQ R g p port h d k stack targets r &&
    match carryEntry g p port h d stack targets k r with
    | .error _=>false
    | .ok (.done _)=>true
    | .ok (.yield u)=>carryReadD D SweepQ R g p port h d stack targets ks u

def finishReadD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) : Bool :=
  directionTopScanCheck D R g s s.player && finishCheck R g s &&
  (allIndices s).any (fun q=>enemy s.cells[q]!.id)

def tailReadD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  if enemy s.cells[q]!.id then
    let t:=damage g s q
    directionTopScanCheck D R g s q &&
      if s.cells[q]!.id==11 then directionTopScanCheck D R g t p && finishReadD D R g (damage g t p)
      else finishReadD D R g t
  else if s.cells[q]!.id==0 then
    let nh:=(td+4-d)%4
    let t:=afterMove p q nh s
    if d==0 then finishReadD D R g t
    else
      let targets:=ray g q nh
      let ks:=List.range' 0 stack.length
      let r : CarryAcc := ⟨[],t⟩
      decide (stack.length≤g.rows.size) &&
      rayPrefixD D R g stack.length q nh &&
      carryReadD D SweepQ R g p ((h+d)%4) h d stack targets ks r &&
      match carryLoop g p ((h+d)%4) h d stack targets ks r with
      | .error _=>false
      | .ok v=>finishReadD D R g v.snd
  else true

def actionReadsD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (s : State) (d : Nat) : Bool :=
  if s.status != 0 || d≥4 then true
  else directionTopScanCheck D R g s s.player &&
    D s.player ((s.cells[s.player]!.h+d)%4) &&
    match step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>true
    | some (q,td)=>
      pushReadD D R g s none (g.rows.size+1) q td &&
      match beginPush g s q td with
      | none=>true
      | some t=>tailReadD D SweepQ R g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

def vertexReadsD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool)
    (v : Vertex) : Bool :=
  if v.any cut then true else
    (List.range 4).all (fun d=>
      if v.isNone && d==(if rev then 0 else 2) then true
      else actionReadsD D SweepQ R g (v.getD root) d)

def auditReadsD (D : Nat→Nat→Bool) (SweepQ : Nat→Nat→Nat→Nat→Bool)
    (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (CrossingTheorems.next g root rev cut) (vertexReadsD D SweepQ R g root rev cut)

theorem audited_actionD {D : Nat→Nat→Bool} {SweepQ : Nat→Nat→Nat→Nat→Bool}
    {R : Nat→Bool} {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Vertex} {n d : Nat} (ha : auditReadsD D SweepQ R g root rev cut=true)
    (hr : Run g root rev cut v n) (hn : v.any cut=false) (hd : d<4)
    (hs : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionReadsD D SweepQ R g (v.getD root) d=true := by
  have h:=auditedFast_run ha hr
  simp only [vertexReadsD,hn,Bool.false_eq_true,if_false] at h
  exact by simpa [hs] using List.all_eq_true.mp h d (List.mem_range.mpr hd)

end HyperbolicBugma.ReadAudit

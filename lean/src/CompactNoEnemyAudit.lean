import FastAudit
import MirrorCompactDefs
import WallNormGeometry
namespace HyperbolicBugma.ReadAudit
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.FirstReturn
open HyperbolicBugma.FastAudit HyperbolicBugma.TransitionFrame
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.WallPortNorm
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def regionNoEnemyB (R : Nat→Bool) (s : State) : Bool :=
  (List.range s.cells.size).all (fun q => !(R q && enemy s.cells[q]!.id))

def tailNoEnemyB (R : Nat→Bool) (g : Geometry) (p h q td d : Nat)
    (stack : List (Nat×Nat×Nat)) (s : State) : Bool :=
  !enemy s.cells[q]!.id &&
    if s.cells[q]!.id==0 then
      let nh:=(td+4-d)%4
      let t:=afterMove p q nh s
      if d==0 then regionNoEnemyB R t
      else
        let ks:=List.range' 0 stack.length
        match carryLoop g p ((h+d)%4) h d stack (ray g q nh) ks ⟨[],t⟩ with
        | .error _=>true
        | .ok a=>regionNoEnemyB R a.snd
    else true

def actionNoEnemyB (R : Nat→Bool) (g : Geometry) (s : State) (d : Nat) : Bool :=
  if s.status != 0 || d≥4 then true
  else match step g s.player ((s.cells[s.player]!.h+d)%4) with
    | none=>true
    | some (q,td)=>
      match beginPush g s q td with
      | none=>true
      | some t=>tailNoEnemyB R g s.player s.cells[s.player]!.h q td d (scan g s s.player) t

def noEnemyVertex (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool)
    (cut : State→Bool) (v : Vertex) : Bool :=
  if v.any cut then true else
    (List.range 4).all (fun d=>if v.isNone && d==(if rev then 0 else 2) then true else actionNoEnemyB R g (v.getD root) d)

def noEnemyAudit (R : Nat→Bool) (g : Geometry) (root : State) (rev : Bool) (cut : State→Bool) : Bool :=
  auditFast (HyperbolicBugma.CrossingTheorems.next g root rev cut) (noEnemyVertex R g root rev cut)

def compactNoEnemy (r : Seed) (rev mirror : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some root=>
    if mirror then noEnemyAudit compactR (normGeometry mirroredCompactGeometry) (mirrorState root) rev compactCut
    else noEnemyAudit compactR (normGeometry compactGeometry) root rev compactCut

theorem regionNoEnemyB_sound {R : Nat→Bool} {s : State} (h : regionNoEnemyB R s=true) :
    ∀ q,R q=true→enemy s.cells[q]!.id=false := by
  intro q hq
  by_cases hq' : q<s.cells.size
  · have hh:=List.all_eq_true.mp h q (List.mem_range.mpr hq')
    simpa [hq] using hh
  · have hh : s.cells[q]! = default := getElem!_neg s.cells q hq'
    simp [hh,enemy]

theorem noEnemyAudited_action {R : Nat→Bool} {g : Geometry} {root : State} {rev : Bool} {cut : State→Bool}
    {v : Vertex} {n d : Nat} (ha : noEnemyAudit R g root rev cut=true)
    (hr : HyperbolicBugma.CrossingTheorems.Run g root rev cut v n) (hc : v.any cut=false)
    (hd : d<4) (hskip : (v.isNone && d==(if rev then 0 else 2))=false) :
    actionNoEnemyB R g (v.getD root) d=true := by
  have h:=auditedFast_run ha hr
  simp only [noEnemyVertex,hc,Bool.false_eq_true,if_false] at h
  exact by simpa [hskip] using (List.all_eq_true.mp h d (List.mem_range.mpr hd))

end HyperbolicBugma.ReadAudit

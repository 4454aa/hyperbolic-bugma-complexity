import GlobalGeometry
import PortAddresses
import FastDistances

namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.FastDistances

def fastStep (T : Atlas) (p h d : Nat) : Option Nat := do
  let r := T.rows[p]!
  let port := (h+d)%4
  let q ← r.links[port]!
  let nh := (h+r.orient[port]!)%4
  let a ← r.links[h]!
  let _ ← T.rows[q]!.links[nh]!
  if d%2=1 then
    let contacts := events1.map (fun e=>T.index.get? (baseTransform r port h e.center))
    if contacts.any (fun e=>match e with | none=>true | some i=>i != a && i==q) then none
    else some (4*q+nh)
  else some (4*q+nh)

def moveChoices (T : Atlas) (goal p h : Nat) (win : Nat) : List (Nat×Nat) :=
  (List.range 4).flatMap fun d =>
    let a := (fastStep T p h d).map (fun q=>(d,q))
    let b := if T.rows[p]!.links[(h+d)%4]! == some goal then [(d,win)] else []
    a.toList++b

structure Network where
  atlas : Atlas
  ports : Array Nat  -- pairs of poses, regular first
  cut : Array (Option Nat)
  goals : Nat×Nat
  base : Array (List (Nat×Nat))

def special (T : Network) := 4*T.atlas.rows.size
def win (T : Network) := special T+1
def posesOf (T : Atlas) (a b : Vec) : Option (Nat×Nat) := do
  let p ← T.index.get? a
  let h ← T.rows[p]!.adjacent.findIdx? (fun q=>q==b)
  return (4*p+h,4*p+(h+2)%4)

def buildNetwork (T : Atlas) : Option Network := do
  let pairs ← (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf T a b)
  if pairs.length != 32 then none else
  let ports := (pairs.flatMap (fun (a,b)=>[a,b])).toArray
  let cut := (pairs.zipIdx).foldl (fun xs (a,i)=>xs.set! (a.1/4) (some i)) (Array.replicate T.rows.size none)
  let goal ← T.index.get? goalCells[0]!
  let heart ← T.index.get? goalCells[1]!
  let base := (Array.range (4*T.rows.size)).map fun i=>moveChoices T goal (i/4) (i%4) (4*T.rows.size+1)
  return ⟨T,ports,cut,(goal,heart),base⟩

def network : Option Network := do
  let T ← templateAtlas
  buildNetwork T

/-- The initial pose is deliberately a distinct node; reaching that same
pose again would be a positive cycle at the identical pose, which can be removed; it is filtered just as in the original first-return BFS. -/
def next (T : Network) (root : Nat) (u : Nat) : List Nat :=
  if u==special T then
    (T.base[T.ports[root]!]!.filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd
  else if u≥special T || T.cut[u/4]!.isSome then []
  else (T.base[u]!.map Prod.snd).filter (fun v=>v != T.ports[root]!)

def table (T : Network) (root : Nat) : Table :=
  generate (special T+2) (special T) (next T root)

structure Trip where
  src : Nat
  dst : Option Nat  -- none means final attack
  cost : Nat
  deriving DecidableEq, Inhabited, Repr

def result (T : Network) (root : Nat) (ls : Table) : List Trip :=
  ((List.range T.ports.size).filterMap fun j=>
    (lookup ls T.ports[j]!).map fun a=>⟨root,some j,a.cost⟩)++
  ((lookup ls (win T)).map (fun a=>⟨root,none,a.cost⟩)).toList

def seamList : Array Vec := #[seam0.v,seam1.v,seam2.v]
def margin : Phi := ⟨4,7⟩

def ownerGroup (root : Nat) : Option Nat := groups.findIdx? (fun gr=>gr.contains (root/2))

def zoneOK (T : Network) (group : List Nat) (p : Nat) : Bool :=
  let lo := (group.foldl min 32)/8
  let hi := (group.foldl max 0)/8
  let x := T.atlas.points[p]!
  if hi-lo>1 then false else
  (if lo=0 then true else ((forward seamList[lo-1]! x).sub margin).positive) &&
  (if hi≥3 then true else ((dot seamList[hi]! x).sub margin).positive)

def rootAudit (T : Network) (root : Nat) (ls : Table) (owner : Array (Option Nat)) :
    Option (Array (Option Nat)) := Id.run do
  if !check ls (special T) (next T root) then return none
  let some gi := ownerGroup root | return none
  let group := groups[gi]!
  let mut out := owner
  for u in [:ls.size] do
    if !(present ls u) then continue
    if u == win T then
      if !group.contains 5 then return none
      continue
    let p := if u==special T then T.ports[root]!/4 else u/4
    let code := if u==special T then T.ports[root]! else u
    if u != special T && T.cut[p]!.isSome then
      let some j := T.ports.toList.findIdx? (fun x=>x==code) | return none
      if !group.contains (j/2) then return none
    else
      if !zoneOK T group p then return none
      if let some old := out[code]! then
        if old != gi then return none
      else out := out.set! code (some gi)
  return some out

def expected : List Trip := [
  ⟨0,some 1,16⟩,
  ⟨0,some 9,1808⟩,
  ⟨0,some 8,1820⟩,
  ⟨0,some 27,9243⟩,
  ⟨0,some 26,9247⟩,
  ⟨1,some 0,16⟩,
  ⟨1,some 9,1810⟩,
  ⟨1,some 8,1822⟩,
  ⟨1,some 27,9245⟩,
  ⟨1,some 26,9249⟩,
  ⟨8,some 9,18⟩,
  ⟨8,some 0,1820⟩,
  ⟨8,some 1,1822⟩,
  ⟨8,some 27,9239⟩,
  ⟨8,some 26,9243⟩,
  ⟨9,some 8,18⟩,
  ⟨9,some 0,1808⟩,
  ⟨9,some 1,1810⟩,
  ⟨9,some 27,9227⟩,
  ⟨9,some 26,9231⟩,
  ⟨26,some 27,16⟩,
  ⟨26,some 9,9231⟩,
  ⟨26,some 8,9243⟩,
  ⟨26,some 0,9247⟩,
  ⟨26,some 1,9249⟩,
  ⟨27,some 26,16⟩,
  ⟨27,some 9,9227⟩,
  ⟨27,some 8,9239⟩,
  ⟨27,some 0,9243⟩,
  ⟨27,some 1,9245⟩,
  ⟨2,some 3,18⟩,
  ⟨3,some 2,18⟩,
  ⟨4,some 5,16⟩,
  ⟨4,some 13,1442⟩,
  ⟨4,some 12,1454⟩,
  ⟨5,some 4,16⟩,
  ⟨5,some 13,1438⟩,
  ⟨5,some 12,1450⟩,
  ⟨12,some 13,18⟩,
  ⟨12,some 5,1450⟩,
  ⟨12,some 4,1454⟩,
  ⟨13,some 12,18⟩,
  ⟨13,some 5,1438⟩,
  ⟨13,some 4,1442⟩,
  ⟨6,some 15,8⟩,
  ⟨6,some 7,16⟩,
  ⟨6,some 14,18⟩,
  ⟨6,some 18,19⟩,
  ⟨6,some 19,21⟩,
  ⟨7,some 14,8⟩,
  ⟨7,some 6,16⟩,
  ⟨7,some 15,16⟩,
  ⟨7,some 18,17⟩,
  ⟨7,some 19,27⟩,
  ⟨14,some 7,8⟩,
  ⟨14,some 6,18⟩,
  ⟨14,some 15,18⟩,
  ⟨14,some 18,19⟩,
  ⟨14,some 19,29⟩,
  ⟨15,some 6,8⟩,
  ⟨15,some 7,16⟩,
  ⟨15,some 14,18⟩,
  ⟨15,some 18,19⟩,
  ⟨15,some 19,21⟩,
  ⟨18,some 7,17⟩,
  ⟨18,some 19,18⟩,
  ⟨18,some 6,19⟩,
  ⟨18,some 15,19⟩,
  ⟨18,some 14,19⟩,
  ⟨19,some 18,18⟩,
  ⟨19,some 6,21⟩,
  ⟨19,some 15,21⟩,
  ⟨19,some 7,27⟩,
  ⟨19,some 14,29⟩,
  ⟨10,some 11,18⟩,
  ⟨10,none,10⟩,
  ⟨11,some 10,18⟩,
  ⟨11,none,10⟩,
  ⟨16,some 17,16⟩,
  ⟨16,some 25,1808⟩,
  ⟨16,some 24,1820⟩,
  ⟨16,some 43,9243⟩,
  ⟨16,some 42,9247⟩,
  ⟨17,some 16,16⟩,
  ⟨17,some 25,1810⟩,
  ⟨17,some 24,1822⟩,
  ⟨17,some 43,9245⟩,
  ⟨17,some 42,9249⟩,
  ⟨24,some 25,18⟩,
  ⟨24,some 16,1820⟩,
  ⟨24,some 17,1822⟩,
  ⟨24,some 43,9239⟩,
  ⟨24,some 42,9243⟩,
  ⟨25,some 24,18⟩,
  ⟨25,some 16,1808⟩,
  ⟨25,some 17,1810⟩,
  ⟨25,some 43,9227⟩,
  ⟨25,some 42,9231⟩,
  ⟨42,some 43,16⟩,
  ⟨42,some 25,9231⟩,
  ⟨42,some 24,9243⟩,
  ⟨42,some 16,9247⟩,
  ⟨42,some 17,9249⟩,
  ⟨43,some 42,16⟩,
  ⟨43,some 25,9227⟩,
  ⟨43,some 24,9239⟩,
  ⟨43,some 16,9243⟩,
  ⟨43,some 17,9245⟩,
  ⟨20,some 21,16⟩,
  ⟨20,some 29,1442⟩,
  ⟨20,some 28,1454⟩,
  ⟨21,some 20,16⟩,
  ⟨21,some 29,1438⟩,
  ⟨21,some 28,1450⟩,
  ⟨28,some 29,18⟩,
  ⟨28,some 21,1450⟩,
  ⟨28,some 20,1454⟩,
  ⟨29,some 28,18⟩,
  ⟨29,some 21,1438⟩,
  ⟨29,some 20,1442⟩,
  ⟨22,some 31,8⟩,
  ⟨22,some 23,16⟩,
  ⟨22,some 30,18⟩,
  ⟨22,some 34,19⟩,
  ⟨22,some 35,21⟩,
  ⟨23,some 30,8⟩,
  ⟨23,some 22,16⟩,
  ⟨23,some 31,16⟩,
  ⟨23,some 34,17⟩,
  ⟨23,some 35,27⟩,
  ⟨30,some 23,8⟩,
  ⟨30,some 22,18⟩,
  ⟨30,some 31,18⟩,
  ⟨30,some 34,19⟩,
  ⟨30,some 35,29⟩,
  ⟨31,some 22,8⟩,
  ⟨31,some 23,16⟩,
  ⟨31,some 30,18⟩,
  ⟨31,some 34,19⟩,
  ⟨31,some 35,21⟩,
  ⟨34,some 23,17⟩,
  ⟨34,some 35,18⟩,
  ⟨34,some 22,19⟩,
  ⟨34,some 31,19⟩,
  ⟨34,some 30,19⟩,
  ⟨35,some 34,18⟩,
  ⟨35,some 22,21⟩,
  ⟨35,some 31,21⟩,
  ⟨35,some 23,27⟩,
  ⟨35,some 30,29⟩,
  ⟨32,some 33,16⟩,
  ⟨32,some 41,1808⟩,
  ⟨32,some 40,1820⟩,
  ⟨32,some 59,9243⟩,
  ⟨32,some 58,9247⟩,
  ⟨33,some 32,16⟩,
  ⟨33,some 41,1810⟩,
  ⟨33,some 40,1822⟩,
  ⟨33,some 59,9245⟩,
  ⟨33,some 58,9249⟩,
  ⟨40,some 41,18⟩,
  ⟨40,some 32,1820⟩,
  ⟨40,some 33,1822⟩,
  ⟨40,some 59,9239⟩,
  ⟨40,some 58,9243⟩,
  ⟨41,some 40,18⟩,
  ⟨41,some 32,1808⟩,
  ⟨41,some 33,1810⟩,
  ⟨41,some 59,9227⟩,
  ⟨41,some 58,9231⟩,
  ⟨58,some 59,16⟩,
  ⟨58,some 41,9231⟩,
  ⟨58,some 40,9243⟩,
  ⟨58,some 32,9247⟩,
  ⟨58,some 33,9249⟩,
  ⟨59,some 58,16⟩,
  ⟨59,some 41,9227⟩,
  ⟨59,some 40,9239⟩,
  ⟨59,some 32,9243⟩,
  ⟨59,some 33,9245⟩,
  ⟨36,some 37,16⟩,
  ⟨36,some 45,1442⟩,
  ⟨36,some 44,1454⟩,
  ⟨37,some 36,16⟩,
  ⟨37,some 45,1438⟩,
  ⟨37,some 44,1450⟩,
  ⟨44,some 45,18⟩,
  ⟨44,some 37,1450⟩,
  ⟨44,some 36,1454⟩,
  ⟨45,some 44,18⟩,
  ⟨45,some 37,1438⟩,
  ⟨45,some 36,1442⟩,
  ⟨38,some 47,8⟩,
  ⟨38,some 39,16⟩,
  ⟨38,some 46,18⟩,
  ⟨38,some 50,19⟩,
  ⟨38,some 51,21⟩,
  ⟨39,some 46,8⟩,
  ⟨39,some 38,16⟩,
  ⟨39,some 47,16⟩,
  ⟨39,some 50,17⟩,
  ⟨39,some 51,27⟩,
  ⟨46,some 39,8⟩,
  ⟨46,some 38,18⟩,
  ⟨46,some 47,18⟩,
  ⟨46,some 50,19⟩,
  ⟨46,some 51,29⟩,
  ⟨47,some 38,8⟩,
  ⟨47,some 39,16⟩,
  ⟨47,some 46,18⟩,
  ⟨47,some 50,19⟩,
  ⟨47,some 51,21⟩,
  ⟨50,some 39,17⟩,
  ⟨50,some 51,18⟩,
  ⟨50,some 38,19⟩,
  ⟨50,some 47,19⟩,
  ⟨50,some 46,19⟩,
  ⟨51,some 50,18⟩,
  ⟨51,some 38,21⟩,
  ⟨51,some 47,21⟩,
  ⟨51,some 39,27⟩,
  ⟨51,some 46,29⟩,
  ⟨52,some 53,16⟩,
  ⟨52,some 61,1442⟩,
  ⟨52,some 60,1454⟩,
  ⟨53,some 52,16⟩,
  ⟨53,some 61,1438⟩,
  ⟨53,some 60,1450⟩,
  ⟨60,some 61,18⟩,
  ⟨60,some 53,1450⟩,
  ⟨60,some 52,1454⟩,
  ⟨61,some 60,18⟩,
  ⟨61,some 53,1438⟩,
  ⟨61,some 52,1442⟩,
  ⟨48,some 49,16⟩,
  ⟨48,some 55,782⟩,
  ⟨48,some 62,784⟩,
  ⟨48,some 54,786⟩,
  ⟨48,some 63,786⟩,
  ⟨48,some 57,1564⟩,
  ⟨48,some 56,1576⟩,
  ⟨49,some 48,16⟩,
  ⟨49,some 55,780⟩,
  ⟨49,some 62,782⟩,
  ⟨49,some 54,784⟩,
  ⟨49,some 63,784⟩,
  ⟨49,some 57,1562⟩,
  ⟨49,some 56,1574⟩,
  ⟨54,some 63,8⟩,
  ⟨54,some 55,16⟩,
  ⟨54,some 62,18⟩,
  ⟨54,some 49,784⟩,
  ⟨54,some 48,786⟩,
  ⟨54,some 57,788⟩,
  ⟨54,some 56,800⟩,
  ⟨55,some 62,8⟩,
  ⟨55,some 54,16⟩,
  ⟨55,some 63,16⟩,
  ⟨55,some 49,780⟩,
  ⟨55,some 48,782⟩,
  ⟨55,some 57,790⟩,
  ⟨55,some 56,802⟩,
  ⟨56,some 57,18⟩,
  ⟨56,some 54,800⟩,
  ⟨56,some 63,800⟩,
  ⟨56,some 55,802⟩,
  ⟨56,some 62,804⟩,
  ⟨56,some 49,1574⟩,
  ⟨56,some 48,1576⟩,
  ⟨57,some 56,18⟩,
  ⟨57,some 54,788⟩,
  ⟨57,some 63,788⟩,
  ⟨57,some 55,790⟩,
  ⟨57,some 62,792⟩,
  ⟨57,some 49,1562⟩,
  ⟨57,some 48,1564⟩,
  ⟨62,some 55,8⟩,
  ⟨62,some 54,18⟩,
  ⟨62,some 63,18⟩,
  ⟨62,some 49,782⟩,
  ⟨62,some 48,784⟩,
  ⟨62,some 57,792⟩,
  ⟨62,some 56,804⟩,
  ⟨63,some 54,8⟩,
  ⟨63,some 55,16⟩,
  ⟨63,some 62,18⟩,
  ⟨63,some 49,784⟩,
  ⟨63,some 48,786⟩,
  ⟨63,some 57,788⟩,
  ⟨63,some 56,800⟩,
]

def sameTrip (xs ys : List Trip) : Bool :=
  xs.length==ys.length && xs.all (fun x=>ys.contains x) && ys.all (fun y=>xs.contains y)

def auditAll (T : Network) : Option (List Trip × Array (Option Nat)) := Id.run do
  let mut owner := Array.replicate (special T) none
  let mut reports := []
  for root in [:64] do
    let ls := table T root
    let some own := rootAudit T root ls owner | return none
    owner := own
    reports := result T root ls ++ reports
  return some (reports,owner)

def allChecked : Bool :=
  match network with
  | none=>false
  | some T =>
    match auditAll T with
    | none=>false
    | some (rs,own)=>sameTrip rs expected && (own.filter Option.isSome).size==60712

-- Run first with a diagnostic summary before the exact native proof.
def report : String :=
  match network with
  | none=>"network construction failed"
  | some T => match auditAll T with
    | none=>"root audit failed"
    | some (rs,own)=>s!"{rs.length} trips, { (own.filter Option.isSome).size } poses; expected {sameTrip rs expected}"

end HyperbolicBugma.GlobalTransport

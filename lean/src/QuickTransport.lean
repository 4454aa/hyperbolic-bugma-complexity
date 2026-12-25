import UnionReach
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport HyperbolicBugma.Game

/-- Exact contact coordinates in the origin frame, invariant across all
boards. Only sixteen direction/heading pairs are ever needed. -/
def relativeContact (port h : Nat) (x : Vec) : Vec :=
  let y:=if (h+4-port)%4=1 then {x with y:=neg x.y} else x
  rotate ((port+3)%4) y

def contactTemplates : Array (List Vec) :=
  (Array.range 16).map (fun i=>events1.map (fun e=>relativeContact (i/4) (i%4) e.center))

theorem template_at {port h : Nat} (hp : port<4) (hh : h<4) :
    contactTemplates[4*port+h]! = events1.map (fun e=>relativeContact port h e.center) := by
  unfold contactTemplates
  have hi : 4*port+h<((Array.range 16).map (fun i=>events1.map
      (fun e=>relativeContact (i/4) (i%4) e.center))).size := by simp;omega
  rw [getElem!_pos ((Array.range 16).map (fun i=>events1.map (fun e=>relativeContact (i/4) (i%4) e.center))) (4*port+h) hi,Array.getElem_map,Array.getElem_range]
  rw [show (4*port+h)/4=port by omega,show (4*port+h)%4=h by omega]

def quickContacts (T : Atlas) (p port h : Nat) : List (Option Nat) :=
  let F:=frameOf T.rows[p]!
  (contactTemplates[4*port+h]!).map (fun x=>T.index.get? (shift F x))

theorem quick_contacts_eq (T : Atlas) (p port h : Nat) (hp : port<4) (hh : h<4) :
    quickContacts T p port h =
      events1.map (fun e=>T.index.get? (baseTransform T.rows[p]! port h e.center)) := by
  unfold quickContacts
  rw [template_at hp hh,List.map_map]
  rfl

/-- The same original relaxed pose rule, with no new geometric model.
Each exact side contact now requires only one shift and one hash query. -/
def quickFastStep (T : Atlas) (p h d : Nat) : Option Nat := do
  let r:=T.rows[p]!
  let port:=(h+d)%4
  let q ← r.links[port]!
  let nh:=(h+r.orient[port]!)%4
  let a ← r.links[h]!
  let _ ← T.rows[q]!.links[nh]!
  if d%2=1 then
    let contacts:=quickContacts T p port h
    if contacts.any (fun e=>match e with | none=>true | some i=>i != a && i==q) then none
    else some (4*q+nh)
  else some (4*q+nh)

theorem quick_fast_eq (T : Atlas) (p h d : Nat) (hh : h<4) :
    quickFastStep T p h d=fastStep T p h d := by
  unfold quickFastStep fastStep
  dsimp only
  rw [quick_contacts_eq T p ((h+d)%4) h (by omega) hh]
  rfl

def quickMoveChoices (T : Atlas) (goal p h win : Nat) : List (Nat×Nat) :=
  (List.range 4).flatMap fun d=>
    let a := (quickFastStep T p h d).map (fun q=>(d,q))
    let b := if T.rows[p]!.links[(h+d)%4]! == some goal then [(d,win)] else []
    a.toList++b

theorem quick_move_eq (T : Atlas) (goal p h win : Nat) (hh : h<4) :
    quickMoveChoices T goal p h win=moveChoices T goal p h win := by
  unfold quickMoveChoices moveChoices
  simp only [quick_fast_eq T p h _ hh]

def quickBaseAt (T : ThinNetwork) (u : Nat) : List (Nat×Nat) :=
  if u<sp T then quickMoveChoices T.atlas T.goals.1 (u/4) (u%4) (wn T) else []

theorem quick_base_eq (T : ThinNetwork) (u : Nat) : quickBaseAt T u=baseAt T u := by
  unfold quickBaseAt baseAt
  rw [quick_move_eq T.atlas T.goals.1 (u/4) (u%4) (wn T) (by omega)]

def quickRootFirst (T : ThinNetwork) (root : Nat) : List Nat :=
  ((quickBaseAt T T.ports[root]!).filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd

def quickNextUnion (T : ThinNetwork) (u : Nat) : List Nat :=
  if u==sp T then (List.range T.ports.size).flatMap (quickRootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (quickBaseAt T u).map Prod.snd

theorem quick_root_eq (T : ThinNetwork) (r : Nat) : quickRootFirst T r=rootFirst T r := by
  unfold quickRootFirst rootFirst;rw [quick_base_eq]

theorem quick_union_eq (T : ThinNetwork) (u : Nat) : quickNextUnion T u=nextUnion T u := by
  unfold quickNextUnion nextUnion
  simp only [quick_base_eq]
  rw [show quickRootFirst T=rootFirst T from funext (quick_root_eq T)]

end HyperbolicBugma.GlobalTransport.Thin

import QuickTransport
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep HyperbolicBugma.LocalGeometry
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport HyperbolicBugma.Game
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Fuse mapping of contact coordinates with the short-circuiting
obstruction test. Blocked lateral moves need not transform every point
in the large stencil. -/
def earlyFastStep (T : Atlas) (p h d : Nat) : Option Nat := do
  let r:=T.rows[p]!
  let port:=(h+d)%4
  let q ← r.links[port]!
  let nh:=(h+r.orient[port]!)%4
  let a ← r.links[h]!
  let _ ← T.rows[q]!.links[nh]!
  if d%2=1 then
    let F:=frameOf r
    let bad:=(contactTemplates[4*port+h]!).any (fun x=>match T.index.get? (shift F x) with
      | none=>true
      | some i=>i != a && i==q)
    if bad then none else some (4*q+nh)
  else some (4*q+nh)

theorem early_fast_eq (T : Atlas) (p h d : Nat) : earlyFastStep T p h d=quickFastStep T p h d := by
  unfold earlyFastStep quickFastStep quickContacts
  simp only [List.any_map]
  rfl

def earlyMoveChoices (T : Atlas) (goal p h win : Nat) : List (Nat×Nat) :=
  (List.range 4).flatMap fun d=>
    let a:=(earlyFastStep T p h d).map (fun q=>(d,q))
    let b:=if T.rows[p]!.links[(h+d)%4]! == some goal then [(d,win)] else []
    a.toList++b

theorem early_move_eq (T : Atlas) (goal p h win : Nat) :
    earlyMoveChoices T goal p h win=quickMoveChoices T goal p h win := by
  unfold earlyMoveChoices quickMoveChoices
  simp only [early_fast_eq]

def earlyBaseAt (T : ThinNetwork) (u : Nat) : List (Nat×Nat) :=
  if u<sp T then earlyMoveChoices T.atlas T.goals.1 (u/4) (u%4) (wn T) else []

theorem early_base_eq (T : ThinNetwork) (u : Nat) : earlyBaseAt T u=quickBaseAt T u := by
  unfold earlyBaseAt quickBaseAt
  rw [early_move_eq]

def earlyRootFirst (T : ThinNetwork) (root : Nat) : List Nat :=
  ((earlyBaseAt T T.ports[root]!).filter (fun (d,_)=>d==(if root%2=0 then 2 else 0))).map Prod.snd

theorem early_root_eq (T : ThinNetwork) (r : Nat) : earlyRootFirst T r=quickRootFirst T r := by
  unfold earlyRootFirst quickRootFirst
  rw [early_base_eq]

def earlyNextUnion (T : ThinNetwork) (u : Nat) : List Nat :=
  if u==sp T then (List.range T.ports.size).flatMap (earlyRootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (earlyBaseAt T u).map Prod.snd

theorem early_union_eq (T : ThinNetwork) (u : Nat) : earlyNextUnion T u=quickNextUnion T u := by
  unfold earlyNextUnion quickNextUnion
  simp only [early_base_eq,show earlyRootFirst T=quickRootFirst T from funext (early_root_eq T)]

end HyperbolicBugma.GlobalTransport.Thin

import MaskedThinBase
import SingleReference
namespace HyperbolicBugma.GlobalTransport.Thin
open HyperbolicBugma.GlobalTransport HyperbolicBugma.GlobalGeometry HyperbolicBugma.FastDistances HyperbolicBugma.Periodic HyperbolicBugma.Physical
set_option maxHeartbeats 1000000

def singleNext (T : ThinNetwork) (u : Nat) : List Nat :=
  if u==sp T then [20,21,28,29].flatMap (quickRootFirst T)
  else if u≥sp T || T.cut[u/4]!.isSome then [] else (quickBaseAt T u).map Prod.snd

def singleSeen (T : ThinNetwork) : Array Bool := sparseReachBool (sp T+2) (sp T) (singleNext T)

def rootSingleThinAt (T : ThinNetwork) (root : Nat) (ls : Table) (u : Nat) : Bool :=
  if !(present ls u) then true
  else if u==wn T then false
  else
    let p := if u==sp T then T.ports[root]!/4 else u/4
    let code := if u==sp T then T.ports[root]! else u
    if u != sp T && T.cut[p]!.isSome then
      match T.ports.toList.findIdx? (fun x=>x==code) with
      | none=>false
      | some j=>[10,14].contains (j/2)
    else (queries T.atlas code).all (fun x=>decide (middleZone x))

theorem rootSingleThinAt_eq (T : ThinNetwork) (root : Nat) (ls : Table) (u : Nat) :
    rootSingleThinAt T root ls u=rootSingleAt (thick T) root ls u := rfl

def fastSingleReferenceChecked : Bool := match buildThin (periodicAtlas 4) with
  | none=>false
  | some T=> let C:=maskedBaseCache T (singleSeen T);[20,21,28,29].all (fun r=>
    let ls:=thinCachedTable T C r
    (List.range ls.size).all (rootSingleThinAt T r ls))

theorem fastSingleReference_eq : fastSingleReferenceChecked=singleReferenceChecked := by
  unfold fastSingleReferenceChecked singleReferenceChecked periodicReference
  rw [buildNetwork_thin]
  cases h:buildThin (periodicAtlas 4) with
  | none=>rfl
  | some T=>
    dsimp only
    simp only [Option.map_some,maskedTable_eq,tableThin_eq]
    have H : ∀ r,rootSingleThinAt T r (table (thick T) r)=rootSingleAt (thick T) r (table (thick T) r) := fun r=>funext (rootSingleThinAt_eq T r _)
    simp only [H] <;> rfl
end HyperbolicBugma.GlobalTransport.Thin

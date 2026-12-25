import FastLabelAudit
import LongLockCore
namespace HyperbolicBugma.LongLock
open HyperbolicBugma.Game HyperbolicBugma.FirstReturn HyperbolicBugma.FastAudit
set_option maxHeartbeats 1500000

def fastAuditOK (r : Stock) (i : Nat) (rev : Bool) : Bool :=
  match rootState r i rev with
  | none=>false
  | some root=>
    let out:=CrossingTheorems.next longGeometry root rev isCut
    match generateLabels out with
    | .error _=>false
    | .ok ls=>checkRoot ls && indexedClosed out ls && indexedParents out ls &&
      ls.all (terminalOK r i) &&
      (rev || !(cleanInventory.any (fun k => decide (k=r))) || !legal r i || ls.any (cleanWitness r i))

def allFastAudit : Bool := inventory.all (fun r=>(List.range 4).all (fun i=>fastAuditOK r i false && fastAuditOK r i true))

def longFastBatch (i : Nat) : Bool :=
  ((inventory.drop (4*i)).take 4).all
    (fun r=>(List.range 4).all fun j=>fastAuditOK r j false && fastAuditOK r j true)

theorem long_fast_partition : ((List.range 4).flatMap (fun i=>(inventory.drop (4*i)).take 4))=inventory := by native_decide

theorem all_flatMap_fast {A B : Type} (xs : List A) (f : A→List B) (p : B→Bool) :
    (xs.flatMap f).all p=xs.all (fun x=>(f x).all p) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.flatMap_cons,List.all_append,ih]

theorem combine_long_fast (h : (List.range 4).all longFastBatch=true) : allFastAudit=true := by
  unfold allFastAudit
  rw [←long_fast_partition,all_flatMap_fast]
  exact h

end HyperbolicBugma.LongLock

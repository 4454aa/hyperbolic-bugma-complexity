import StripStockCore
import LongLockLogic
namespace HyperbolicBugma.ConcreteStockNetwork
open HyperbolicBugma.GadgetSource HyperbolicBugma.StripStockCore
open HyperbolicBugma.LongLock (Stock inventory cleanInventory)

def actualLongContract : LockContract Stock where
  stockLabel:=HyperbolicBugma.LongLockLogic.label
  inventory:=inventory
  cleanInventory:=cleanInventory
  visitsLock:=HyperbolicBugma.LongLockLogic.visit
  clean_is_inventory:=HyperbolicBugma.LongLockLogic.clean_is_inventory
  visit_sound:=by
    intro r t i j hr hi hv
    exact HyperbolicBugma.LongLockLogic.visit_sound hr hi hv
  visit_complete:=by
    intro r i hi hc ha
    exact HyperbolicBugma.LongLockLogic.visit_complete hi hc ha
  clean_label_exists:=by
    intro a h
    exact HyperbolicBugma.LongLockLogic.clean_label_exists ⟨a.1,h.1⟩ ⟨a.2,h.2⟩

theorem actual_stock_source_iff {S : Instance} {w : Nat} (hS : Valid S) (B : Bandwidth S w) :
    physicalSolvable actualLongContract B ↔ solvable S :=
  physical_source_iff actualLongContract hS B

end HyperbolicBugma.ConcreteStockNetwork

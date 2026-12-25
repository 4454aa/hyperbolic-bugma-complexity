import CellList
import CompactActualFrameRuns
import InitialInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.PushFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.MirrorTemplate HyperbolicBugma.GlobalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames lockRows

def mapObject (n l b : Nat) (o : Object) : Object :=
  (compactIndex n l b o.1,o.2.1,compactHeading n l b o.1 o.2.2)
def mapObjects (n l b : Nat) (xs : List Object) : List Object := xs.map (mapObject n l b)
def mappedEntity (n l b q : Nat) (a : Entity) : Entity :=
  mapEntity (compactOff n l b) q (if b==1 then mirrorEntity a else a)

theorem mapped_obj_entity {n l b : Nat} {o : Object} (hh : o.2.2<4) :
    objEntity (mapObject n l b o)=mappedEntity n l b o.1 (objEntity o) := by
  rcases o with ⟨q,id,h⟩
  by_cases hid : id=0
  · subst id
    cases hb:(b==1)<;>simp [objEntity,mapObject,mappedEntity,mapEntity,mirrorEntity,hb]
  · rw [show mappedEntity n l b q (objEntity (q,id,h)) =
        ⟨id,heading (compactOff n l b) q (normalizedHeading (b==1) h)⟩ by
        cases hb:(b==1)<;>simp [objEntity,mappedEntity,mapEntity,mirrorEntity,normalizedHeading,hid,hb]]
    simp [objEntity,mapObject,hid,compact_heading_factor n l b q hh]

theorem mapped_default (n l b q : Nat) : mappedEntity n l b q default=default := by
  cases hb:(b==1)<;>simp [mappedEntity,mapEntity,mirrorEntity,hb]
  all_goals rfl

theorem mapped_fold_read {n l b q : Nat} (hb : b<2) (xs : List Object)
    (hhead : ∀ o∈xs,o.2.2<4) (a : Entity) :
    (mapObjects n l b xs).foldl (readObj (compactIndex n l b q)) (mappedEntity n l b q a) =
      mappedEntity n l b q (xs.foldl (readObj q) a) := by
  induction xs generalizing a with
  | nil=>rfl
  | cons o xs ih=>
    simp only [mapObjects,List.map_cons,List.foldl_cons]
    have hq : (mapObject n l b o).1=compactIndex n l b q ↔ o.1=q := by
      constructor
      · intro he;exact compactIndex_inj hb _ _ he
      · intro he; exact congrArg (compactIndex n l b) he
    have hre : readObj (compactIndex n l b q) (mappedEntity n l b q a) (mapObject n l b o) =
        mappedEntity n l b q (readObj q a o) := by
      simp only [readObj,hq]
      split
      · rename_i he
        rw [mapped_obj_entity (hhead o (by simp)),he]
      · rfl
    rw [hre]
    exact ih (fun v hv=>hhead v (List.mem_cons_of_mem _ hv)) _

theorem mapObjects_read {n l b q : Nat} (hb : b<2) (xs : List Object)
    (hhead : ∀ o∈xs,o.2.2<4) :
    objectCell (mapObjects n l b xs) (compactIndex n l b q)=mappedEntity n l b q (objectCell xs q) := by
  unfold objectCell
  have h:=mapped_fold_read (n:=n) (l:=l) (q:=q) hb xs hhead default
  rw [mapped_default] at h
  exact h

theorem mappedEntity_normalized {s : State} {n l b q : Nat} (hq : q<s.cells.size) :
    mappedEntity n l b q s.cells[q]! =
      mapEntity (compactOff n l b) q (normalizedRoot b s).cells[q]! := by
  cases hb : (b==1)
  · simp [mappedEntity,normalizedRoot,hb]
  · simp only [mappedEntity,normalizedRoot,hb,if_true,mirrorState]
    have hqm : q<(s.cells.map mirrorEntity).size := by simpa using hq
    rw [getElem!_pos (s.cells.map mirrorEntity) q hqm,Array.getElem_map,←getElem!_pos s.cells q hq]

theorem mapObjects_stock (n l b : Nat) (r : Seed) :
    mapObjects n l b (LongLock.oldStock r).entities=placedStock n l b r := rfl
end HyperbolicBugma.GlobalTransport

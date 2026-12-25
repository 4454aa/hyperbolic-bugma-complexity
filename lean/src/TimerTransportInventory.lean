import TimerSentinel
import CarrierPathsNormalized
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.ReadAudit HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames pFrames lockFrame

def timerCarry (p h a ah : Nat) : List Object := [(p,1,h),(a,103,ah)]
def fixedObjects (n : Nat) (get : Nat→Seed) (goal : List Object) : List Object :=
  stockList n get++goal
def inventoryAt (xs : List Object) (j : Nat) : Option Entity :=
  let e:=objectCell xs j
  if e.id=0 then none else some e

def CarryFree (xs : List Object) (p a : Nat) : Prop :=
  ∀ o∈xs,o.1≠p ∧ o.1≠a

def NonzeroObjects (xs : List Object) : Prop := ∀ o∈xs,o.2.1≠0

theorem fixed_nonzero {n e eh v vh : Nat} {get : Nat→Seed} (hg : StockValid n get) :
    NonzeroObjects (fixedObjects n get (goalObjects e eh v vh)) := by
  intro o ho
  unfold fixedObjects at ho
  rcases List.mem_append.mp ho with ho|ho
  · obtain ⟨i,hi,h⟩:=List.mem_flatMap.mp ho
    rcases o with ⟨q,id,hd⟩
    have H:=placed_stock_heart (hg i (List.mem_range.mp hi)) h
    intro he
    change id=0 at he
    subst id
    simp [heart] at H
  · simp only [goalObjects,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> simp

theorem readObj_nonzero_preserved {q : Nat} {a : Entity} (ha : a.id≠0)
    (xs : List Object) (hx : NonzeroObjects xs) :
    (xs.foldl (readObj q) a).id≠0 := by
  induction xs generalizing a with
  | nil=>exact ha
  | cons o os ih=>
    rw [List.foldl_cons]
    apply ih _ (fun u hu=>hx u (List.mem_cons_of_mem _ hu))
    unfold readObj
    split
    · exact hx o (by simp)
    · exact ha

theorem present_implies_nonzero {xs : List Object} {q : Nat} {o : Object}
    (hx : NonzeroObjects xs) (ho : o∈xs) (hq : o.1=q) (a : Entity) :
    (xs.foldl (readObj q) a).id≠0 := by
  induction xs generalizing a with
  | nil=>simp at ho
  | cons u us ih=>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp ho with h|h
    · subst u
      have hNZ : (readObj q a o).id≠0 := by
        simp only [readObj,hq,if_true,objEntity,Entity.id]
        exact hx o (by simp)
      exact readObj_nonzero_preserved hNZ us (fun x hx'=>hx x (List.mem_cons_of_mem _ hx'))
    · exact ih (fun x hx'=>hx x (List.mem_cons_of_mem _ hx')) h _

theorem inventory_none_iff_absent {xs : List Object} (hx : NonzeroObjects xs) {q : Nat} :
    inventoryAt xs q=none ↔ ∀ o∈xs,o.1≠q := by
  constructor
  · intro h o ho hq
    have hNZ := present_implies_nonzero hx ho hq (default : Entity)
    unfold inventoryAt objectCell at h
    simp [hNZ] at h
  · intro ha
    rw [inventoryAt,objectCell_absent ha]
    rfl

theorem carryFree_from_inventory {xs : List Object} (hNZ : NonzeroObjects xs)
    {p a : Nat} (hp : inventoryAt xs p=none) (ha : inventoryAt xs a=none) :
    CarryFree xs p a := fun o ho=>
      ⟨(inventory_none_iff_absent hNZ).mp hp o ho,(inventory_none_iff_absent hNZ).mp ha o ho⟩

theorem timerBoard_normalized (n : Nat) (get : Nat→Seed) (p : Nat) (carry goal : List Object) :
    EmptyNormalized (timerBoard n get p carry goal) :=
  normalized_fold (normalized_replicate _ _) _

/-- The stationary inventory consists of exactly stock and goal. On the
two carried cells it is empty because those roles are disjoint from
every fixed object. -/
theorem timerBoard_rest_exact {n p h a ah : Nat} {get : Nat→Seed} {goal : List Object}
    (hf : CarryFree (fixedObjects n get goal) p a) {j : Nat}
    (hj : j<(periodicAtlas n).rows.size) :
    restCell (timerBoard n get p (timerCarry p h a ah) goal) p a j =
      inventoryAt (fixedObjects n get goal) j := by
  have hread : (timerBoard n get p (timerCarry p h a ah) goal).cells[j]! =
      objectCell (timerCarry p h a ah++fixedObjects n get goal) j := by
    unfold timerBoard fixedObjects
    rw [initial_read _ _ _ _ hj,List.append_assoc]
  by_cases hp : j=p
  · subst j
    have ha : ∀ o∈fixedObjects n get goal,o.1≠p := fun o ho=>(hf o ho).1
    rw [inventoryAt,objectCell_absent ha];simp [restCell] <;> rfl
  · by_cases ha : j=a
    · subst j
      have ha' : ∀ o∈fixedObjects n get goal,o.1≠a := fun o ho=>(hf o ho).2
      rw [inventoryAt,objectCell_absent ha'];simp [restCell] <;> rfl
    · have hcarry : ∀ o∈timerCarry p h a ah,o.1≠j := by
        intro o ho
        simp only [timerCarry,List.mem_cons,List.not_mem_nil,or_false] at ho
        rcases ho with rfl|rfl
        · exact Ne.symm hp
        · exact Ne.symm ha
      have hh : (timerBoard n get p (timerCarry p h a ah) goal).cells[j]! =
          objectCell (fixedObjects n get goal) j := by
        rw [hread]
        unfold objectCell
        rw [List.foldl_append,read_absent _ _ hcarry]
      simp [restCell,inventoryAt,hp,ha,hh]

theorem timerBoard_carry_reads {n p h a ah : Nat} {get : Nat→Seed} {goal : List Object}
    (hp : p<(periodicAtlas n).rows.size) (ha : a<(periodicAtlas n).rows.size)
    (hne : p≠a) (hf : CarryFree (fixedObjects n get goal) p a) :
    (timerBoard n get p (timerCarry p h a ah) goal).cells[p]! =⟨1,h⟩ ∧
    (timerBoard n get p (timerCarry p h a ah) goal).cells[a]! =⟨103,ah⟩ := by
  have hfp : ∀ o∈fixedObjects n get goal,o.1≠p := fun o ho=>(hf o ho).1
  have hfa : ∀ o∈fixedObjects n get goal,o.1≠a := fun o ho=>(hf o ho).2
  constructor
  · unfold timerBoard
    rw [initial_read _ _ _ _ hp,List.append_assoc]
    change objectCell (timerCarry p h a ah++fixedObjects n get goal) p=_
    unfold objectCell
    rw [List.foldl_append,read_absent _ _ hfp]
    simp [timerCarry,readObj,objEntity,Ne.symm hne]
  · unfold timerBoard
    rw [initial_read _ _ _ _ ha,List.append_assoc]
    change objectCell (timerCarry p h a ah++fixedObjects n get goal) a=_
    unfold objectCell
    rw [List.foldl_append,read_absent _ _ hfa]
    simp [timerCarry,readObj,objEntity]

/-- Every actual parked object is in the exact periodic parked point set,
not only an arbitrary compact cell. -/
theorem stock_point_parked {n q id h : Nat} {get : Nat→Seed}
    (hn : 3≤n) (hg : StockValid n get) (hm : (q,id,h)∈stockList n get) :
    q<(pFrames n).size ∧ (pFrames n)[q]!.c0∈parkedN n := by
  obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hm
  have hiB:=List.mem_range.mp hi
  obtain ⟨⟨p,j,k⟩,hp,he⟩:=List.mem_map.mp hx
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  have hc:=seed_stock_slot (hg i hiB) hp
  have hf:=compact_frame_at hn (by omega : i/2<n) (by omega : i%2<2) hc.1 hc.2
  have hpark : compactFrames[p]!.c0∈compactParked := by
    rw [←compact_source_frame hc.1]
    exact seed_stock_position (hg i hiB) hp
  refine ⟨hf.1,?_⟩
  rw [hf.2]
  exact parkedN_members.mpr ⟨i/2,by omega,i%2,by omega,List.mem_map.mpr ⟨_,hpark,rfl⟩⟩

theorem inventory_none_from_geometry {n j e eh v vh : Nat} {get : Nat→Seed}
    (hn : 3≤n) (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hp : (pFrames n)[j]!.c0∉parkedN n)
    (he : (pFrames n)[j]!.c0≠goalCells[0]!) (hv : (pFrames n)[j]!.c0≠goalCells[1]!) :
    inventoryAt (fixedObjects n get (goalObjects e eh v vh)) j=none := by
  apply (inventory_none_iff_absent (fixed_nonzero hg)).mpr
  intro o ho hEq
  unfold fixedObjects at ho
  rcases List.mem_append.mp ho with ho|ho
  · rcases o with ⟨q,id,h⟩
    have H:=stock_point_parked hn hg ho
    change q=j at hEq
    subst j
    exact hp H.2
  · simp only [goalObjects,List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl
    · change e=j at hEq;subst j
      exact he hG.2.2.2.2.1
    · change v=j at hEq;subst j
      exact hv hG.2.2.2.2.2.1

end HyperbolicBugma.GlobalTransport

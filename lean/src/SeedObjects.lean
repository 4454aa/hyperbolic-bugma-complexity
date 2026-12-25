import CellList
import CompactActualFrameRuns
import InitialInventory
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate
open HyperbolicBugma.CellList
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] compactGeometry lockRows seeds clean cuts

structure CompactCarrier where
  p : Nat
  h : Nat
  v : Nat
  vh : Nat
  deriving DecidableEq, Repr

def CompactCarrier.objects (c : CompactCarrier) : List Object :=
  [(c.p,1,c.h),(c.v,103,c.vh)]

def compactCarrierOf (s : State) : Option CompactCarrier := do
  let p:=s.player
  let h:=s.cells[p]!.h
  let (v,vh)←step compactGeometry p h
  return ⟨p,h,v,vh⟩

def carrierStock (r : Seed) (c : CompactCarrier) : List Object :=
  (LongLock.oldStock r).entities++c.objects

def checkCarrierStock (r : Seed) (rev : Bool) : Bool :=
  match compactTwinRoot r rev with
  | none=>false
  | some s=>match compactCarrierOf s with
    | none=>false
    | some c=>
      (r.atPort<4) && (s.cells.size==257) && (s.status==0) &&
      c.p==cuts[r.atPort]!.p && c.h==(if rev then (cuts[r.atPort]!.h+2)%4 else cuts[r.atPort]!.h) &&
      compactR c.p && compactR c.v && c.p != c.v &&
      c.h<4 && c.vh<4 &&
      ((LongLock.oldStock r).entities.all (fun o=>o.1 != c.p && o.1 != c.v)) &&
      ((List.range 257).all (fun q=> !(compactR q) ||
        decide (s.cells[q]! =objectCell (carrierStock r c) q)))

theorem carrier_stock_checked : seeds.all (fun r=>checkCarrierStock r false && checkCarrierStock r true)=true := by native_decide

theorem carrier_of_sound {s : State} {c : CompactCarrier} (h : compactCarrierOf s=some c) :
    c.p=s.player ∧ c.h=s.cells[s.player]!.h ∧ step compactGeometry c.p c.h=some (c.v,c.vh) := by
  unfold compactCarrierOf at h
  cases hstep : step compactGeometry s.player s.cells[s.player]!.h with
  | none=>simp [hstep,bind,Option.bind] at h
  | some v=>
    rcases v with ⟨v,vh⟩
    simp only [hstep,bind,Option.bind,pure,Option.some.injEq] at h
    subst c
    exact ⟨rfl,rfl,hstep⟩

theorem carrier_stock_sound {r : Seed} (hr : r∈seeds) {rev : Bool} {s : State}
    (hs : compactTwinRoot r rev=some s) :
    ∃ c,compactCarrierOf s=some c ∧ r.atPort<4 ∧ s.cells.size=257 ∧ s.status=0 ∧
      c.p=cuts[r.atPort]!.p ∧ c.h=(if rev then (cuts[r.atPort]!.h+2)%4 else cuts[r.atPort]!.h) ∧
      compactR c.p=true ∧ compactR c.v=true ∧ c.p≠c.v ∧ c.h<4 ∧ c.vh<4 ∧
      (∀ o∈(LongLock.oldStock r).entities,o.1≠c.p ∧ o.1≠c.v) ∧
      ∀ q,compactR q=true→s.cells[q]! =objectCell (carrierStock r c) q := by
  have hc:=List.all_eq_true.mp carrier_stock_checked r hr
  simp only [Bool.and_eq_true] at hc
  have hh : checkCarrierStock r rev=true := by cases rev <;> simp_all
  unfold checkCarrierStock at hh
  rw [hs] at hh
  cases he : compactCarrierOf s with
  | none=>simp [he] at hh
  | some c=>
    simp only [he,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hh
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hsize⟩,hstatus⟩,hp⟩,hh'⟩,hrp⟩,hrv⟩,hneq⟩,hh4⟩,hvh4⟩,hstock⟩,hcell⟩:=hh
    refine ⟨c,rfl,ha,hsize,hstatus,hp,hh',hrp,hrv,hneq,hh4,hvh4,?_,?_⟩
    · intro o ho
      have h:=List.all_eq_true.mp hstock o ho
      simpa only [Bool.and_eq_true,bne_iff_ne] using h
    · intro q hq
      have hlt : q<257 := by
        simp only [compactR,Bool.and_eq_true,decide_eq_true_eq] at hq
        exact hq.1.1
      have h:=List.all_eq_true.mp hcell q (List.mem_range.mpr hlt)
      simpa [hq] using h

end HyperbolicBugma.GlobalTransport

import SeedObjects
import PlacedObjectRead
import FlatRead
import TimerLocalCut
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.PushFrame HyperbolicBugma.WriteFrame
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.DamageFrame
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames lockRows seeds clean cuts

def stockList (n : Nat) (get : Nat→Seed) : List Object :=
  (List.range (2*n)).flatMap fun i=>placedStock n (i/2) (i%2) (get i)

def StockValid (n : Nat) (get : Nat→Seed) : Prop := ∀ i<2*n,get i∈seeds

def timerBoard (n : Nat) (get : Nat→Seed) (p : Nat) (carry goal : List Object) : State :=
  (carry++stockList n get++goal).foldl install
    ⟨Array.replicate (periodicAtlas n).rows.size default,p,0⟩

theorem timerBoard_size (n : Nat) (get : Nat→Seed) (p : Nat) (carry goal : List Object) :
    (timerBoard n get p carry goal).cells.size=(periodicAtlas n).rows.size := by
  simp [timerBoard,fold_install_size]
theorem timerBoard_player (n : Nat) (get : Nat→Seed) (p : Nat) (carry goal : List Object) :
    (timerBoard n get p carry goal).player=p := fold_install_player _ _
theorem timerBoard_status (n : Nat) (get : Nat→Seed) (p : Nat) (carry goal : List Object) :
    (timerBoard n get p carry goal).status=0 := fold_install_status _ _

theorem placed_other_absent {n l b q i : Nat} {get : Nat→Seed}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hq : compactSlot q)
    (hg : StockValid n get) (hi : i<2*n) (hne : i≠2*l+b)
    {o : Object} (ho : o∈placedStock n (i/2) (i%2) (get i)) :
    o.1≠compactIndex n l b q := by
  rcases o with ⟨z,j,h⟩
  obtain ⟨p,hp,he⟩:=placed_stock_slot (hg i hi) ho
  intro hz
  have hd:=compact_slots_disjoint hn (by omega : i/2<n) hl (by omega : i%2<2) hb hp hq (he.symm.trans hz)
  exact hne (by omega)

theorem stockList_read {n l b q : Nat} {get : Nat→Seed}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hq : compactSlot q)
    (hg : StockValid n get) (a : Entity) :
    (stockList n get).foldl (readObj (compactIndex n l b q)) a =
      (placedStock n l b (get (2*l+b))).foldl (readObj (compactIndex n l b q)) a := by
  unfold stockList
  have hi : 2*l+b∈List.range (2*n) := List.mem_range.mpr (by omega)
  have hh:=flat_read_single (List.range (2*n)) (fun i=>placedStock n (i/2) (i%2) (get i))
      (q:=compactIndex n l b q) a List.nodup_range hi
      (fun j hj hne o ho=>placed_other_absent hn hl hb hq hg (List.mem_range.mp hj) hne ho)
  simpa only [show (2*l+b)/2=l by omega,show (2*l+b)%2=b by omega] using hh

theorem carrierStock_head {r : Seed} (hr : r∈seeds) {c : CompactCarrier}
    (hh : c.h<4) (hvh : c.vh<4) :
    ∀ o∈carrierStock r c,o.2.2<4 := by
  intro o ho
  rcases List.mem_append.mp ho with ho|ho
  · rcases o with ⟨q,id,h⟩
    exact (compact_stock_heart hr ho).2
  · simp only [CompactCarrier.objects,List.mem_cons,List.mem_nil_iff,or_false] at ho
    rcases ho with rfl|rfl
    · exact hh
    · exact hvh

theorem mapped_carrier_stock_commute {n l b : Nat} (hb : b<2) {r : Seed} {c : CompactCarrier}
    (hstock : ∀ o∈(LongLock.oldStock r).entities,o.1≠c.p ∧ o.1≠c.v)
    {q : Nat} (a : Entity) :
    (mapObjects n l b c.objects++placedStock n l b r).foldl (readObj q) a =
      (mapObjects n l b (carrierStock r c)).foldl (readObj q) a := by
  simp only [carrierStock,mapObjects,List.map_append]
  change _ = (placedStock n l b r++mapObjects n l b c.objects).foldl _ a
  apply read_commute
  intro o ho v hv he
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ho
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hv
  have hi:=compactIndex_inj hb _ _ he
  have hne:=hstock y hy
  simp only [CompactCarrier.objects,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl
  · exact hne.1 hi.symm
  · exact hne.2 hi.symm

theorem timerBoard_active_read {n l b q : Nat} {get : Nat→Seed} {c : CompactCarrier} {goal : List Object}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hq : compactR q=true)
    (hg : StockValid n get)
    (hheads : c.h<4 ∧ c.vh<4)
    (hstock : ∀ o∈(LongLock.oldStock (get (2*l+b))).entities,o.1≠c.p ∧ o.1≠c.v)
    (hgoal : ∀ o∈goal,o.1≠compactIndex n l b q) :
    (timerBoard n get (compactIndex n l b c.p) (mapObjects n l b c.objects) goal).cells[compactIndex n l b q]! =
      mappedEntity n l b q (objectCell (carrierStock (get (2*l+b)) c) q) := by
  have hslot:=compactR_slot hq
  have hi:compactIndex n l b q<(periodicAtlas n).rows.size := by
    rw [periodic_rows_size]
    exact (compact_frame_at hn hl hb hslot.1 hslot.2).1
  unfold timerBoard
  rw [initial_read _ _ _ _ hi]
  unfold objectCell
  simp only [List.foldl_append]
  rw [read_absent goal _ hgoal,stockList_read hn hl hb hslot hg]
  rw [←List.foldl_append,mapped_carrier_stock_commute hb hstock]
  exact mapObjects_read hb _ (carrierStock_head (hg _ (by omega)) hheads.1 hheads.2)

theorem timerBoard_root_related {n l b : Nat} {get : Nat→Seed} {r : Seed} {rev : Bool} {s : State}
    {c : CompactCarrier} {goal : List Object}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hg : StockValid n get)
    (hr : r=get (2*l+b)) (hs : compactTwinRoot r rev=some s) (hc : compactCarrierOf s=some c)
    (hgoal : ∀ o∈goal,∀ q,compactR q=true→o.1≠compactIndex n l b q) :
    related (fun q=>compactR q=true) (compactIndex n l b) (compactOff n l b)
      (normalizedRoot b s) (timerBoard n get (compactIndex n l b c.p) (mapObjects n l b c.objects) goal) := by
  subst r
  obtain ⟨c',hc',ha,hsize,hstatus,hp,hh,hrp,hrv,hneq,hh4,hvh4,hstock,hcell⟩ :=
    carrier_stock_sound (hg _ (by omega : 2*l+b<2*n)) hs
  have he: c'=c := Option.some.inj (hc'.symm.trans hc)
  subst c'
  have hcp:=carrier_of_sound hc
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have hslot:=compactR_slot hq
    have hsrc : q<s.cells.size := by
      rw [hsize];simp only [compactR,Bool.and_eq_true,decide_eq_true_eq] at hq
      exact hq.1.1
    have htarget := (compact_frame_at hn hl hb hslot.1 hslot.2).1
    refine ⟨?_,?_,?_⟩
    · cases hrev:(b==1)<;>simpa [normalizedRoot,mirrorState,hrev] using hsrc
    · rw [timerBoard_size,periodic_rows_size];exact htarget
    · rw [timerBoard_active_read hn hl hb hq hg ⟨hh4,hvh4⟩ hstock (fun o ho=>hgoal o ho q hq),
        ←hcell q hq,mappedEntity_normalized hsrc]
  · rw [timerBoard_player,hcp.1]
    cases hrev:(b==1)<;>simp [normalizedRoot,mirrorState,hrev]
  · rw [timerBoard_status]
    cases hrev:(b==1)<;>simp [normalizedRoot,mirrorState,hrev,hstatus]

end HyperbolicBugma.GlobalTransport

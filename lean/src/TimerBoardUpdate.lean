import TimerBoard
import GaugeFrameRuns
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.DamageFrame
open HyperbolicBugma.OutsideBasic HyperbolicBugma.CellList
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] compactIndex compactFrames lockRows seeds clean cuts

def stockUpdate (get : Nat→Seed) (i : Nat) (r : Seed) : Nat→Seed :=
  fun j=>if j=i then r else get j

theorem stockUpdate_valid {n i : Nat} {get : Nat→Seed} {r : Seed}
    (hg : StockValid n get) (hr : r∈seeds) : StockValid n (stockUpdate get i r) := by
  intro j hj
  by_cases he:j=i <;> simp [stockUpdate,he,hg j hj,hr]

theorem slot_compactR {p : Nat} (hp : compactSlot p) : compactR p=true := by
  obtain ⟨ha,hb⟩:=compact_slot_exclusions hp
  have hc : p<257 := by rw [←compact_frames_size];exact hp.1
  simp [compactR,ha,hb,hc]

theorem placedStock_region {n l b : Nat} {r : Seed} (hr : r∈seeds) {o : Object}
    (ho : o∈placedStock n l b r) : imageRegion compactR (compactIndex n l b) o.1 := by
  rcases o with ⟨q,id,h⟩
  obtain ⟨p,hp,he⟩:=placed_stock_slot hr ho
  exact ⟨p,slot_compactR hp,he.symm⟩

theorem carrier_region {n l b : Nat} {c : CompactCarrier} (hp : compactR c.p=true)
    (hv : compactR c.v=true) {o : Object} (ho : o∈mapObjects n l b c.objects) :
    imageRegion compactR (compactIndex n l b) o.1 := by
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ho
  simp only [CompactCarrier.objects,List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl
  · exact ⟨c.p,hp,rfl⟩
  · exact ⟨c.v,hv,rfl⟩

theorem flat_read_congr {α : Type} (xs : List α) (f g : α→List Object) (q : Nat) (a : Entity)
    (h : ∀ i∈xs,∀ a,(f i).foldl (readObj q) a=(g i).foldl (readObj q) a) :
    (xs.flatMap f).foldl (readObj q) a=(xs.flatMap g).foldl (readObj q) a := by
  induction xs generalizing a with
  | nil=>rfl
  | cons i xs ih=>
    simp only [List.flatMap_cons,List.foldl_append]
    rw [h i (by simp) a]
    exact ih _ (fun j hj=>h j (List.mem_cons_of_mem _ hj))

theorem stockList_outside_update {n l b q : Nat} {get : Nat→Seed} {r : Seed}
    (hb : b<2) (hl : l<n) (hg : StockValid n get) (hr : r∈seeds)
    (hout : ¬imageRegion compactR (compactIndex n l b) q) (a : Entity) :
    (stockList n get).foldl (readObj q) a=
      (stockList n (stockUpdate get (2*l+b) r)).foldl (readObj q) a := by
  unfold stockList
  apply flat_read_congr
  intro i hi z
  by_cases he:i=2*l+b
  · subst i
    rw [show (2*l+b)/2=l by omega,show (2*l+b)%2=b by omega]
    have hold : ∀ o∈placedStock n l b (get (2*l+b)),o.1≠q := by
      intro o ho he
      have hp:=placedStock_region (hg _ (List.mem_range.mp hi)) ho
      rw [he] at hp
      exact hout hp
    have hnew : ∀ o∈placedStock n l b r,o.1≠q := by
      intro o ho he
      have hp:=placedStock_region hr ho
      rw [he] at hp
      exact hout hp
    simp only [stockUpdate,ite_self,if_pos rfl]
    change (placedStock n l b (get (2*l+b))).foldl (readObj q) z=(placedStock n l b r).foldl (readObj q) z
    rw [read_absent _ _ hold,read_absent _ _ hnew]
  · simp [stockUpdate,he]

theorem timerBoard_outside_update {n l b : Nat} {get : Nat→Seed} {r : Seed}
    (hb : b<2) (hl : l<n) (hg : StockValid n get) (hr : r∈seeds)
    {p p' : Nat} {carry carry' goal : List Object}
    (hc : ∀ o∈carry,imageRegion compactR (compactIndex n l b) o.1)
    (hc' : ∀ o∈carry',imageRegion compactR (compactIndex n l b) o.1) :
    Outside (imageRegion compactR (compactIndex n l b))
      (timerBoard n get p carry goal)
      (timerBoard n (stockUpdate get (2*l+b) r) p' carry' goal) := by
  refine ⟨by rw [timerBoard_size,timerBoard_size],?_⟩
  intro q hq hout
  rw [timerBoard_size] at hq
  unfold timerBoard
  rw [initial_read _ _ _ _ hq,initial_read _ _ _ _ hq]
  unfold objectCell
  simp only [List.foldl_append]
  have ha : ∀ o∈carry,o.1≠q := by
    intro o ho he
    have hh:=hc o ho
    rw [he] at hh
    exact hout hh
  have ha' : ∀ o∈carry',o.1≠q := by
    intro o ho he
    have hh:=hc' o ho
    rw [he] at hh
    exact hout hh
  rw [read_absent carry _ ha,read_absent carry' _ ha',
      stockList_outside_update hb hl hg hr hout]

theorem state_extensional {s t : State} (hs : s.cells.size=t.cells.size)
    (hp : s.player=t.player) (ht : s.status=t.status)
    (he : ∀ q,q<s.cells.size→s.cells[q]! = t.cells[q]!) : s=t := by
  have hc : s.cells=t.cells := by
    apply Array.ext hs
    intro i hi hj
    have hh:=he i hi
    rw [getElem!_pos s.cells i hi,getElem!_pos t.cells i hj] at hh
    exact hh
  cases s;cases t;simp_all

/-- Active-template equality plus outside confinement determines the
    entire actual global state, not just its abstract lock labels. -/
theorem moduleRel_unique {R : Nat→Bool} {f off : Nat→Nat} {Root s t u : State}
    (ht : moduleRel R f off Root s t) (hu : moduleRel R f off Root s u) : t=u := by
  have hsz:=ht.2.1.trans hu.2.1.symm
  apply state_extensional hsz (ht.1.2.1.trans hu.1.2.1.symm) (ht.1.2.2.trans hu.1.2.2.symm)
  intro q hq
  by_cases he : imageRegion R f q
  · obtain ⟨p,hp,hf⟩:=he
    subst q
    exact (ht.1.1 p hp).2.2.trans (hu.1.1 p hp).2.2.symm
  · have hroot : q<Root.cells.size := by rwa [←ht.2.1]
    exact (ht.2.2 q hroot he).trans (hu.2.2 q hroot he).symm

/-- A real locked-segment end point accepted by the local seed checker
    is exactly the global inventory board with just this seed updated. -/
theorem timerBoard_return_update {n l b : Nat} {get : Nat→Seed} {r : Seed} {s t : State}
    {rev : Bool} {c c' : CompactCarrier} {goal : List Object}
    (hn : 3≤n) (hl : l<n) (hb : b<2) (hg : StockValid n get) (hr : r∈seeds)
    (hp : compactR c.p=true) (hv : compactR c.v=true)
    (hp' : compactR c'.p=true) (hv' : compactR c'.v=true)
    (hs : compactTwinRoot r rev=some s) (hc : compactCarrierOf s=some c')
    (hgoal : ∀ o∈goal,∀ q,compactR q=true→o.1≠compactIndex n l b q)
    (hm : moduleRel compactR (compactIndex n l b) (compactOff n l b)
      (timerBoard n get (compactIndex n l b c.p) (mapObjects n l b c.objects) goal) (normalizedRoot b s) t) :
    t=timerBoard n (stockUpdate get (2*l+b) r) (compactIndex n l b c'.p) (mapObjects n l b c'.objects) goal := by
  apply moduleRel_unique hm
  constructor
  · apply timerBoard_root_related hn hl hb (stockUpdate_valid hg hr) _ hs hc hgoal
    simp [stockUpdate]
  · exact timerBoard_outside_update hb hl hg hr
      (fun o ho=>carrier_region hp hv ho) (fun o ho=>carrier_region hp' hv' ho)
end HyperbolicBugma.GlobalTransport

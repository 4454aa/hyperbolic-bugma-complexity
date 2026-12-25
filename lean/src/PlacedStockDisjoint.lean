import PeriodicInitialStock
import CompactSourceBase
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] lockRows compactFrames compactIndex lockFrame
theorem seed_slot_checked : seeds.all (fun r=>(LongLock.oldStock r).entities.all
    (fun (q,_,_)=>q<compactFrames.size && compactCore.contains compactFrames[q]!.c0))=true := by native_decide
theorem seed_stock_slot {r : Seed} (hr : r∈seeds) {q id h : Nat}
    (hm : (q,id,h)∈(LongLock.oldStock r).entities) : compactSlot q := by
  have hk := List.all_eq_true.mp (List.all_eq_true.mp seed_slot_checked r hr) (q,id,h) hm
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
  exact ⟨hk.1,List.contains_iff_mem.mp hk.2⟩

/-- Distinct compact locks have disjoint actual indices on every depth,
including their parking stock and two carrier ports. -/
theorem compact_slots_disjoint {n l l' b b' p q : Nat}
    (hn : 3≤n) (hl : l<n) (hl' : l'<n) (hb : b<2) (hb' : b'<2)
    (hp : compactSlot p) (hq : compactSlot q)
    (he : compactIndex n l b p=compactIndex n l' b' q) :
    l=l' ∧ b=b' := by
  have h1:=compact_frame_at hn hl hb hp.1 hp.2
  have h2:=compact_frame_at hn hl' hb' hq.1 hq.2
  rw [he] at h1
  have hh:=compact_modules_disjoint hb hb' hp.2 hq.2 (h1.2.symm.trans h2.2)
  exact ⟨hh.1,hh.2.1⟩

theorem placed_stock_slot {n l b : Nat} {r : Seed} (hr : r∈seeds)
    {z id h : Nat} (hm : (z,id,h)∈placedStock n l b r) :
    ∃ q,compactSlot q ∧ z=compactIndex n l b q := by
  obtain ⟨⟨q,j,k⟩,hh,he⟩:=List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  exact ⟨q,seed_stock_slot hr hh,he.1.symm⟩

theorem placed_stock_disjoint {n l l' b b' : Nat} {r r' : Seed}
    (hn : 3≤n) (hl : l<n) (hl' : l'<n) (hb : b<2) (hb' : b'<2)
    (hr : r∈seeds) (hr' : r'∈seeds) {z id h id' h' : Nat}
    (hm : (z,id,h)∈placedStock n l b r)
    (hm' : (z,id',h')∈placedStock n l' b' r') : l=l' ∧ b=b' := by
  obtain ⟨p,hp,he⟩:=placed_stock_slot hr hm
  obtain ⟨q,hq,he'⟩:=placed_stock_slot hr' hm'
  exact compact_slots_disjoint hn hl hl' hb hb' hp hq (he.symm.trans he')

theorem initial_stock_in_bounds {n z id h : Nat} (hn : 3≤n)
    (hm : (z,id,h)∈initialPlacedStock n) : z<(pFrames n).size := by
  obtain ⟨i,hi,hx⟩:=List.mem_flatMap.mp hm
  have hidx:=List.mem_range.mp hi
  obtain ⟨q,hq,he⟩:=placed_stock_slot (initial_seed_mem (by omega : i%2<2)) hx
  rw [he]
  exact (compact_frame_at hn (by omega : i/2<n) (by omega : i%2<2) hq.1 hq.2).1
end HyperbolicBugma.GlobalTransport

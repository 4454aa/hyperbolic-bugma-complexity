import PlacedStockDisjoint
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
attribute [local irreducible] lockRows compactFrames compactIndex lockFrame

theorem seed_stock_single_checked : seeds.all (fun r=>
  let xs := (LongLock.oldStock r).entities
  xs.all (fun (q,id,h)=>xs.all (fun (q',id',h')=>q != q' || (id==id' && h==h'))))=true := by native_decide

theorem seed_stock_single {r : Seed} (hr : r∈seeds) {q id h id' h' : Nat}
    (hm : (q,id,h)∈(LongLock.oldStock r).entities)
    (hm' : (q,id',h')∈(LongLock.oldStock r).entities) : id=id' ∧ h=h' := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp seed_stock_single_checked r hr) (q,id,h) hm) (q,id',h') hm'
  simpa only [bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] using hh

theorem placed_stock_single {n l b : Nat} {r : Seed} (hb : b<2) (hr : r∈seeds)
    {v id h id' h' : Nat}
    (hm : (v,id,h)∈placedStock n l b r)
    (hm' : (v,id',h')∈placedStock n l b r) : id=id' ∧ h=h' := by
  obtain ⟨⟨p,j,k⟩,ha,he⟩:=List.mem_map.mp hm
  obtain ⟨⟨q,j',k'⟩,ha',he'⟩:=List.mem_map.mp hm'
  simp only [Prod.mk.injEq] at he he'
  have hpq:=compactIndex_inj hb p q (he.1.trans he'.1.symm)
  subst q
  obtain ⟨hj,hk⟩:=seed_stock_single hr ha ha'
  subst j';subst k'
  exact ⟨he.2.1.symm.trans he'.2.1,he.2.2.symm.trans he'.2.2⟩

theorem initial_stock_single {n v id h id' h' : Nat} (hn : 3≤n)
    (hm : (v,id,h)∈initialPlacedStock n)
    (hm' : (v,id',h')∈initialPlacedStock n) : id=id' ∧ h=h' := by
  obtain ⟨i,hi,hs⟩:=List.mem_flatMap.mp hm
  obtain ⟨j,hj,hs'⟩:=List.mem_flatMap.mp hm'
  have hi':=List.mem_range.mp hi
  have hj':=List.mem_range.mp hj
  have hdiv:=placed_stock_disjoint hn (by omega : i/2<n) (by omega : j/2<n)
      (by omega : i%2<2) (by omega : j%2<2)
      (initial_seed_mem (by omega : i%2<2)) (initial_seed_mem (by omega : j%2<2)) hs hs'
  have hij : i=j := by omega
  subst j
  exact placed_stock_single (by omega : i%2<2) (initial_seed_mem (by omega : i%2<2)) hs hs'

theorem seed_carrier_exclusion : seeds.all (fun r=>(LongLock.oldStock r).entities.all
    (fun (q,_,_)=>q != 240 && q != 241))=true := by native_decide

theorem carrier_slots_checked : compactSlot 240 ∧ compactSlot 241 := by
  constructor <;> exact ⟨by native_decide,by native_decide⟩

theorem initial_carrier_stock_disjoint {n q id h : Nat} (hn : 3≤n)
    (hm : (q,id,h)∈initialPlacedStock n) :
    q≠compactIndex n 0 0 240 ∧ q≠compactIndex n 0 0 241 := by
  obtain ⟨i,hi,hm⟩:=List.mem_flatMap.mp hm
  have hi':=List.mem_range.mp hi
  have hseed:=initial_seed_mem (by omega : i%2<2)
  obtain ⟨⟨p,j,k⟩,hs,he⟩:=List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  have hps:=seed_stock_slot hseed hs
  have hx:=List.all_eq_true.mp (List.all_eq_true.mp seed_carrier_exclusion _ hseed) _ hs
  simp only [Bool.and_eq_true,bne_iff_ne] at hx
  constructor <;> intro hh
  · have hd:=compact_slots_disjoint hn (by omega : i/2<n) (by omega : 0<n)
      (by omega : i%2<2) (by decide : 0<2) hps carrier_slots_checked.1 (he.1.trans hh)
    have h0:i=0:=by omega
    subst i
    exact hx.1 (compactIndex_inj (by decide : 0<2) _ _ (he.1.trans hh))
  · have hd:=compact_slots_disjoint hn (by omega : i/2<n) (by omega : 0<n)
      (by omega : i%2<2) (by decide : 0<2) hps carrier_slots_checked.2 (he.1.trans hh)
    have h0:i=0:=by omega
    subst i
    exact hx.2 (compactIndex_inj (by decide : 0<2) _ _ (he.1.trans hh))
end HyperbolicBugma.GlobalTransport

import PeriodicParkedCore
import LockPlacementDisjoint
import StockView
namespace HyperbolicBugma.GlobalTransport
set_option maxRecDepth 10000
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse
open HyperbolicBugma.Game HyperbolicBugma.LockCheck


theorem parked_core : compactParked.all (fun p=>compactCore.contains p)=true := by native_decide


theorem seed_stock_parked :
    seeds.all (fun r=>(LongLock.oldStock r).entities.all (fun (q,_,_)=>compactParked.contains lockRows[q]!.center))=true := by native_decide

theorem seed_stock_position {r : Seed} (hr : r∈seeds) {q id h : Nat}
    (hmem : (q,id,h)∈(LongLock.oldStock r).entities) : lockRows[q]!.center∈compactParked := by
  have h:=List.all_eq_true.mp seed_stock_parked r hr
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h _ hmem)

theorem parked_core_mem {x : Vec} (hx : x∈compactParked) : x∈compactCore :=
  List.contains_iff_mem.mp (List.all_eq_true.mp parked_core x hx)

theorem parked_open {n l b : Nat} (hn : 3≤n) (hl : l<n) (hb : b<2) {x : Vec}
    (hx : x∈parkedAt l b) : x∈periodicMap n := by
  obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
  exact compact_lock_open hn hl hb (parked_core_mem hy)

theorem parked_at_inj {l l' b b' : Nat} (hb : b<2) (hb' : b'<2) {x : Vec}
    (hx : x∈parkedAt l b) (hx' : x∈parkedAt l' b') : l=l' ∧ b=b' := by
  obtain ⟨u,hu,he⟩:=List.mem_map.mp hx
  obtain ⟨v,hv,he'⟩:=List.mem_map.mp hx'
  have h:=compact_modules_disjoint hb hb' (parked_core_mem hu) (parked_core_mem hv) (he.trans he'.symm)
  exact ⟨h.1,h.2.1⟩


theorem all_parked_open {n : Nat} (hn : 3≤n) {x : Vec} (h : x∈parkedN n) : x∈periodicMap n := by
  obtain ⟨l,hl,b,hb,hx⟩:=parkedN_members.mp h
  exact parked_open hn hl hb hx


end HyperbolicBugma.GlobalTransport

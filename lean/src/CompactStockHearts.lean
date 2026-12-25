import PeriodicStock
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem compact_stock_hearts_checked :
    seeds.all (fun r=>(LongLock.oldStock r).entities.all (fun (_,id,h)=>heart id && decide (h<4)))=true := by native_decide

theorem compact_stock_heart {r : Seed} (hr : r∈seeds) {q id h : Nat}
    (hm : (q,id,h)∈(LongLock.oldStock r).entities) : heart id=true ∧ h<4 := by
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp compact_stock_hearts_checked r hr) (q,id,h) hm
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using hh

theorem heart_not_enemy {id : Nat} (h : heart id=true) : enemy id=false := by
  have h0 : id≠11 ∧ id≠21 := by
    constructor <;> intro he <;> subst id <;> simp [heart] at h
  simp [enemy,h0.1,h0.2]

end HyperbolicBugma.GlobalTransport

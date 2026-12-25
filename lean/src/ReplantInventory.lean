import CompactReturn
import TimerBoardUpdate
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.ReadAudit HyperbolicBugma.MirrorTemplate HyperbolicBugma.CellList
set_option maxRecDepth 10000
set_option maxHeartbeats 0
attribute [local irreducible] compactGeometry lockRows seeds clean cuts

def replantSeed (r : Seed) (j : Nat) : Option Seed :=
  (replant r.state r.atPort j).map fun s=>⟨r.b,r.t,j,s⟩
def replantSeedCheck (r : Seed) (j : Nat) : Bool :=
  match replantSeed r j with
  | none=>false
  | some r' => containsSeed r' && decide (LongLock.oldStock r'=LongLock.oldStock r)
def replantCleanCheck (r : Seed) (j : Nat) : Bool :=
  match replantSeed r j with
  | none=>false
  | some r' => decide (r'∈clean)

theorem all_replant_checked : seeds.all (fun r=>(List.range 4).all (fun j=>replantSeedCheck r j))=true := by native_decide
theorem all_replant_clean_checked : clean.all (fun r=>(List.range 4).all (fun j=>replantCleanCheck r j))=true := by native_decide
theorem clean_seed_checked : clean.all (fun r=>containsSeed r)=true := by native_decide
theorem clean_seed_mem {r : Seed} (hr : r∈clean) : r∈seeds :=
  (HyperbolicBugma.LockTheorems.containsSeed_iff r).mp (List.all_eq_true.mp clean_seed_checked r hr)

theorem replantSeed_fields {r r' : Seed} {j : Nat} (h : replantSeed r j=some r') :
    r'.b=r.b ∧ r'.t=r.t ∧ r'.atPort=j ∧ replant r.state r.atPort j=some r'.state := by
  unfold replantSeed at h
  cases he:replant r.state r.atPort j with
  | none=>simp [he] at h
  | some s=>
    rw [he] at h
    have hh : (⟨r.b,r.t,j,s⟩:Seed)=r' := Option.some.inj h
    subst r'
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem replant_seed {r : Seed} (hr : r∈seeds) {j : Nat} (hj : j<4) :
    ∃ r',replantSeed r j=some r' ∧ r'∈seeds ∧ LongLock.oldStock r'=LongLock.oldStock r ∧
      r'.atPort=j ∧ seedLock r'=seedLock r := by
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp all_replant_checked r hr) j (List.mem_range.mpr hj)
  unfold replantSeedCheck at hc
  cases he:replantSeed r j with
  | none=>simp [he] at hc
  | some r'=>
    simp only [he,Bool.and_eq_true,decide_eq_true_eq] at hc
    have hf:=replantSeed_fields he
    exact ⟨r',rfl,(HyperbolicBugma.LockTheorems.containsSeed_iff _).mp hc.1,hc.2,hf.2.2.1,by simp [seedLock,hf.1,hf.2.1]⟩

theorem replant_clean {r : Seed} (hr : r∈clean) {j : Nat} (hj : j<4) :
    ∃ r',replantSeed r j=some r' ∧ r'∈clean ∧ LongLock.oldStock r'=LongLock.oldStock r ∧
      r'.atPort=j ∧ seedLock r'=seedLock r := by
  obtain ⟨r',he,hm,hstock,hp,hlabel⟩:=replant_seed (clean_seed_mem hr) hj
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp all_replant_clean_checked r hr) j (List.mem_range.mpr hj)
  simp only [replantCleanCheck,he,decide_eq_true_eq] at hc
  exact ⟨r',he,hc,hstock,hp,hlabel⟩

theorem stockList_update_same {n i : Nat} {get : Nat→Seed} {r : Seed}
    (he : LongLock.oldStock r=LongLock.oldStock (get i)) :
    stockList n (stockUpdate get i r)=stockList n get := by
  unfold stockList
  have hh : ∀ xs : List Nat,
    xs.flatMap (fun j=>placedStock n (j/2) (j%2) (stockUpdate get i r j)) =
    xs.flatMap (fun j=>placedStock n (j/2) (j%2) (get j)) := by
      intro xs
      induction xs with
      | nil=>rfl
      | cons j xs ih=>
        simp only [List.flatMap_cons,ih]
        by_cases h:j=i
        · subst j;simp [stockUpdate,placedStock,he]
        · simp [stockUpdate,h]
  exact hh _

theorem timerBoard_update_same_stock {n i p : Nat} {get : Nat→Seed} {r : Seed} {carry goal : List Object}
    (he : LongLock.oldStock r=LongLock.oldStock (get i)) :
    timerBoard n (stockUpdate get i r) p carry goal=timerBoard n get p carry goal := by
  unfold timerBoard
  rw [stockList_update_same he]

end HyperbolicBugma.GlobalTransport

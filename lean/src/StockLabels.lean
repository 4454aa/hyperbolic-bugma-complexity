import CompactReturn
import TimerBoardUpdate
import RecursivePhysical
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.LockCheck HyperbolicBugma.RecursivePhysical
open HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def stockLabels : (n : Nat)→(Nat→Seed)→RecursivePhysical.Stock n
  | 0,_=>.nil
  | n+1,get=>.layer (seedLock (get 0)) (seedLock (get 1)) (stockLabels n (fun i=>get (i+2)))

def portLabel (l b j : Nat) : Nat := 8*l+4*b+j

def logicalBoard (n : Nat) (get : Nat→Seed) (l b j : Nat) : RecursivePhysical.State n :=
  ⟨portLabel l b j,stockLabels n get⟩

theorem seed_initial_label0 : seedLock (initialCompactSeed 0)=q10 := by native_decide
theorem seed_initial_label1 : seedLock (initialCompactSeed 1)=q01 := by native_decide

theorem stockLabels_start (n : Nat) :
    stockLabels n (fun i=>initialCompactSeed (i%2))=startStock n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [stockLabels,startStock,seed_initial_label0,seed_initial_label1,Nat.zero_mod,show 1%2=1 by decide]
    have he : (fun i:Nat=>initialCompactSeed ((i+2)%2))=(fun i=>initialCompactSeed (i%2)) := by
      funext i
      congr 1
      omega
    rw [he,ih]

theorem logical_initial (n : Nat) :
    logicalBoard n (fun i=>initialCompactSeed (i%2)) 0 0 1=left n := by
  simp [logicalBoard,left,portLabel,stockLabels_start]

theorem stock_update_shift {get : Nat→Seed} {i : Nat} (hi : i≥2) (r : Seed) :
    (fun j=>stockUpdate get i r (j+2))=
      stockUpdate (fun j=>get (j+2)) (i-2) r := by
  funext j
  have he : j+2=i ↔ j=i-2 := by omega
  simp [stockUpdate,he]
theorem stock_update_tail {get : Nat→Seed} {i : Nat} (hi : i<2) (r : Seed) :
    (fun j=>stockUpdate get i r (j+2))=(fun j=>get (j+2)) := by
  funext j
  simp [stockUpdate,show j+2≠i by omega]

theorem stock_labels_congr {n : Nat} {get get' : Nat→Seed}
    (h : ∀ i<2*n,seedLock (get i)=seedLock (get' i)) :
    stockLabels n get=stockLabels n get' := by
  induction n generalizing get get' with
  | zero=>rfl
  | succ n ih=>
    simp only [stockLabels,Stock.layer.injEq]
    exact ⟨h 0 (by omega),h 1 (by omega),ih (fun j hj=>h (j+2) (by omega))⟩

theorem stock_labels_update_same {n i : Nat} {get : Nat→Seed} {r : Seed}
    (h : seedLock r=seedLock (get i)) :
    stockLabels n (stockUpdate get i r)=stockLabels n get := by
  apply stock_labels_congr
  intro j hj
  by_cases he:j=i
  · subst j;simpa [stockUpdate] using h
  · simp [stockUpdate,he]

theorem encode_decode {j : Nat} (hj : j<4) : encodePort (decodePort j)=j := by
  have h:j=0∨j=1∨j=2∨j=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem abstract_lock_edge {n l b j j' : Nat} {get : Nat→Seed} {r : Seed}
    (hl : l<n) (hb : b<2) (hj : j<4) (hj' : j'<4)
    (h : (seedLock (get (2*l+b))).cross (decodePort j)=some (decodePort j',seedLock r)) :
    RecursivePhysical.Edge (logicalBoard n get l b j)
      (logicalBoard n (stockUpdate get (2*l+b) r) l b j') (if j%2==0 then 94 else 98) := by
  induction n generalizing l get with
  | zero=>omega
  | succ n ih=>
    cases l with
    | zero=>
      have hbb:b=0∨b=1:=by omega
      rcases hbb with rfl|rfl
      · have hh : (seedLock (get 0)).cross (decodePort j)=some (decodePort j',seedLock r) := by simpa using h
        have hm : parentCross ⟨j,seedLock (get 0),seedLock (get 1),false⟩ =
            some (⟨j',seedLock r,seedLock (get 1),false⟩,if j%2==0 then 94 else 98) := by
          simp [parentCross,show ¬j≥8 by omega,show j<4 by omega,Nat.mod_eq_of_lt hj,hh,encode_decode hj',
            bind,Option.bind,Pure.pure]
        have he:=RecursivePhysical.Edge.lock (stockLabels n (fun i=>get (i+2))) hm
        simp only [logicalBoard,stockLabels,portLabel,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
        rw [stock_update_tail (by decide : 0<2)]
        simpa [stockUpdate] using he
      · have hh : (seedLock (get 1)).cross (decodePort j)=some (decodePort j',seedLock r) := by simpa using h
        have hm : parentCross ⟨4+j,seedLock (get 0),seedLock (get 1),false⟩ =
            some (⟨4+j',seedLock (get 0),seedLock r,false⟩,if j%2==0 then 94 else 98) := by
          simp [parentCross,show ¬4+j≥8 by omega,show ¬4+j<4 by omega,
            show (4+j)%4=j by omega,show (4+j)%2=j%2 by omega,hh,encode_decode hj',
            bind,Option.bind,Pure.pure]
        have he:=RecursivePhysical.Edge.lock (stockLabels n (fun i=>get (i+2))) hm
        simp only [logicalBoard,stockLabels,portLabel,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero]
        rw [stock_update_tail (by decide : 1<2)]
        simpa [stockUpdate] using he
    | succ l=>
      have hl':l<n:=by omega
      have hshift : (seedLock (get (2*l+b+2))).cross (decodePort j)=some (decodePort j',seedLock r) := by
        simpa only [show 2*l+b+2=2*(l+1)+b by omega] using h
      have hit:=ih (get:=fun i=>get (i+2)) hl' hshift
      have he:=RecursivePhysical.Edge.child (seedLock (get 0)) (seedLock (get 1)) hit
      have htail := stock_update_shift (get:=get) (i:=2*(l+1)+b) (by omega) r
      have hidx : 2*(l+1)+b-2=2*l+b:=by omega
      rw [hidx] at htail
      have hh0 : 0≠2*(l+1)+b := by omega
      have hh1 : 1≠2*(l+1)+b := by omega
      simp only [logicalBoard,stockLabels,portLabel]
      rw [htail]
      simp only [stockUpdate,if_neg hh0,if_neg hh1]
      simpa [logicalBoard,stockLabels,portLabel,childLift,
        show 8*(l+1)+4*b+j=8+(8*l+4*b+j) by omega,
        show 8*(l+1)+4*b+j'=8+(8*l+4*b+j') by omega] using he

end HyperbolicBugma.GlobalTransport

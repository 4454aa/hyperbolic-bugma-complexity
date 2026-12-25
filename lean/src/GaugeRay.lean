import GaugeScan
import DirectionalRay
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.PushFrame

def gaugeRayMap (f off : Nat→Nat) (xs : List (Nat×Nat)) :=
  xs.map (fun (p,h)=>(f p,heading off p h))
theorem rayPrefix_checkedOff {D : Nat→Nat→Bool} {R : Nat→Bool} {f off : Nat→Nat} {g g' : Geometry}
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {n m m' p h : Nat} (hm : n≤m) (hm' : n≤m')
    (hc : rayPrefixD D R g n p h=true) :
    (rayAux g' m' (f p) (heading off p h)).take n=gaugeRayMap f off ((rayAux g m p h).take n) := by
  induction n generalizing m m' p h with
  | zero=>simp [gaugeRayMap]
  | succ n ih=>
    cases m with
    | zero=>omega
    | succ m =>
      cases m' with
      | zero=>omega
      | succ m' =>
        simp only [rayPrefixD,Bool.and_eq_true,decide_eq_true_eq] at hc
        have hh:=hstep p h hc.1.1.1 hc.1.1.2 hc.1.2
        cases he : step g p h with
        | none=>simp [rayAux,he,hh,gaugeRayMap]
        | some z=>
          rcases z with ⟨q,th⟩
          simp only [he,Bool.and_eq_true] at hc hh
          rw [rayAux,rayAux,he,hh]
          change ((f q,heading off q th)::rayAux g' m' (f q) (heading off q th)).take (n+1) = gaugeRayMap f off (((q,th)::rayAux g m q th).take (n+1))
          simp only [List.take_succ_cons,gaugeRayMap,List.map_cons]
          congr 1
          exact ih (m:=m) (m':=m') (by omega) (by omega) hc.2.2

theorem rayPrefix_getOff {D : Nat→Nat→Bool} {R : Nat→Bool} {f off : Nat→Nat} {g g' : Geometry}
    (hstep : DirectionMatchOff D (fun q=>R q=true) f off g g')
    {n p h k : Nat} (hm : n≤g.rows.size) (hm' : n≤g'.rows.size) (hk : k<n)
    (hc : rayPrefixD D R g n p h=true) :
    (ray g' (f p) (heading off p h))[k]?=((ray g p h)[k]?).map (fun (q,th)=>(f q,heading off q th)) := by
  have hp:=rayPrefix_checkedOff hstep hm hm' hc
  have hh:=congrArg (fun xs : List (Nat×Nat)=>xs[k]?) hp
  simpa [ray,gaugeRayMap,List.getElem?_take,hk,List.getElem?_map] using hh


end HyperbolicBugma.GuardedScan

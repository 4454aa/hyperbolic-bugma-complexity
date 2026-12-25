import DirectionalReadPrimitives
import DirectionalScan
import GuardedRaySound
namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game HyperbolicBugma.PushFrame

theorem rayPrefix_checkedD {D : Nat→Nat→Bool} {R : Nat→Bool} {f : Nat→Nat} {g g' : Geometry}
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {n m m' p h : Nat} (hm : n≤m) (hm' : n≤m')
    (hc : rayPrefixD D R g n p h=true) :
    (rayAux g' m' (f p) h).take n=rayMap f ((rayAux g m p h).take n) := by
  induction n generalizing m m' p h with
  | zero=>simp [rayMap]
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
        | none=>simp [rayAux,he,hh,rayMap]
        | some z=>
          rcases z with ⟨q,th⟩
          simp only [he,Bool.and_eq_true] at hc hh
          rw [rayAux,rayAux,he,hh]
          change ((f q,th)::rayAux g' m' (f q) th).take (n+1) = rayMap f (((q,th)::rayAux g m q th).take (n+1))
          simp only [List.take_succ_cons,rayMap,List.map_cons]
          congr 1
          exact ih (m:=m) (m':=m') (by omega) (by omega) hc.2.2

theorem rayPrefix_getD {D : Nat→Nat→Bool} {R : Nat→Bool} {f : Nat→Nat} {g g' : Geometry}
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {n p h k : Nat} (hm : n≤g.rows.size) (hm' : n≤g'.rows.size) (hk : k<n)
    (hc : rayPrefixD D R g n p h=true) :
    (ray g' (f p) h)[k]?=((ray g p h)[k]?).map (fun (q,th)=>(f q,th)) := by
  have hp:=rayPrefix_checkedD hstep hm hm' hc
  have hh:=congrArg (fun xs : List (Nat×Nat)=>xs[k]?) hp
  simpa [ray,rayMap,List.getElem?_take,hk,List.getElem?_map] using hh

theorem rayPrefix_get_headingD {D : Nat→Nat→Bool} {R : Nat→Bool} {f : Nat→Nat} {g g' : Geometry}
    (hstep : DirectionMatch D (fun q=>R q=true) f g g')
    {n p h k : Nat} (hm : n≤g.rows.size) (hm' : n≤g'.rows.size) (hk : k<n)
    (hc : rayPrefixD D R g n p h=true) :
    (ray g' (f p) h)[k]?=((ray g p h)[k]?).map (fun (q,th)=>(f q,heading (fun _=>0) q th)) := by
  rw [rayPrefix_getD hstep hm hm' hk hc]
  cases he : (ray g p h)[k]? with
  | none=>rfl
  | some z=>
    rcases z with ⟨q,th⟩
    have hh := ray_heading g p h (q,th) (List.mem_of_getElem? he)
    simp [heading,Nat.mod_eq_of_lt hh]

end HyperbolicBugma.GuardedScan

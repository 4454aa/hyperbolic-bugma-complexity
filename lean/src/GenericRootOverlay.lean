import CarrierOverlay
import CrossingTransport

namespace HyperbolicBugma.GenericRootOverlay
open HyperbolicBugma.Game HyperbolicBugma.CrossingTransport
open HyperbolicBugma.CarrierOverlay HyperbolicBugma.CellList HyperbolicBugma.WriteFrame

def root (g : Geometry) (n : Nat) (cut : Nat×Nat)
    (stock : List Object) (rev : Bool) : Option State := do
  let (p,h0) := cut
  let h := (h0+if rev then 2 else 0)%4
  let (v,vh) ← step g p h
  let (e,eh) ← poseFor g sentinel
  let (a,ah) ← step g e eh
  let s : State := ⟨Array.replicate n default,p,0⟩
  let s := stock.foldl (fun s (q,id,hh) => write s q id hh) s
  return write (write (write (write s p 1 h) v 103 vh) e 11 eh) a 101 ah

theorem root_exact {g : Geometry} {n p h0 a ah e eh v vh : Nat}
    {stock : List Object} {rev : Bool}
    (hA:step g p ((h0+if rev then 2 else 0)%4)=some (a,ah))
    (hE:poseFor g sentinel=some (e,eh))
    (hV:step g e eh=some (v,vh)) :
    root g n (p,h0) stock rev=some (buildRoot n p ((h0+if rev then 2 else 0)%4) a ah e eh v vh stock) := by
  simp [root,hA,hE,hV,buildRoot,install,List.foldl_append]
  rfl

theorem root_data {g : Geometry} {n : Nat} {cut : Nat×Nat} {stock : List Object} {rev : Bool} {s : State}
    (hs:root g n cut stock rev=some s) :
    ∃ p h0 a ah e eh v vh,cut=(p,h0) ∧
      step g p ((h0+if rev then 2 else 0)%4)=some (a,ah) ∧
      poseFor g sentinel=some (e,eh) ∧
      step g e eh=some (v,vh) ∧
      s=buildRoot n p ((h0+if rev then 2 else 0)%4) a ah e eh v vh stock := by
  rcases cut with ⟨p,h0⟩
  cases hA:step g p ((h0+if rev then 2 else 0)%4) with
  | none=>simp [root,hA] at hs
  | some u=>
    rcases u with ⟨a,ah⟩
    cases hE:poseFor g sentinel with
    | none=>simp [root,hA,hE] at hs
    | some et=>
      rcases et with ⟨e,eh⟩
      cases hV:step g e eh with
      | none=>simp [root,hA,hE,hV] at hs
      | some vt=>
        rcases vt with ⟨v,vh⟩
        exact ⟨p,h0,a,ah,e,eh,v,vh,rfl,hA,rfl,hV,Option.some.inj (hs.symm.trans (root_exact hA hE hV))⟩

end HyperbolicBugma.GenericRootOverlay

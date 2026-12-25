import CompactReturn
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma HyperbolicBugma.LockCheck HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
attribute [local irreducible] seeds

def allowedCheck (r : Seed) : Bool :=
  ((seedLock r).cross (decodePort r.atPort)).isSome == seedAllowed r
theorem seedAllowed_checked : seeds.all allowedCheck=true := by native_decide
theorem seedAllowed_of_cross {r : Seed} (hr:r∈seeds) {j : Nat} {q : Lock}
    (h : (seedLock r).cross (decodePort r.atPort)=some (decodePort j,q)) :
    seedAllowed r=true := by
  have h0:=List.all_eq_true.mp seedAllowed_checked r hr
  simpa [allowedCheck,h] using h0
end HyperbolicBugma.GlobalTransport

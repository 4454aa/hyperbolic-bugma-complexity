import DirectionalScan
import GuardedPush
namespace HyperbolicBugma.GuardedPush
open HyperbolicBugma.Game HyperbolicBugma.GuardedScan
/-- Only if the push actually follows another neighbor is that direction
read. Terminal empty, wrong-colored and protected cells do not require
any adjacency query outside the source module. -/
def pushReadD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) (s : State) (p : Option Nat) :
    Nat→Nat→Nat→Bool
  | 0,_,_=>false
  | fuel+1,q,d=>
    R q && canonical s.cells[q]! && decide (d<4) &&
    if s.cells[q]!.id==0 || !heart s.cells[q]!.id || p==some q then true
    else D q d &&
      match step g q d with
      | none=>true
      | some (r,hd)=>decide (hd<4) && pushReadD D R g s p fuel r hd

end HyperbolicBugma.GuardedPush

namespace HyperbolicBugma.GuardedScan
open HyperbolicBugma.Game
/-- The carrier consumes at most the original stack length of targets.
The checker stops at the first real wall and never visits other ray cells. -/
def rayPrefixD (D : Nat→Nat→Bool) (R : Nat→Bool) (g : Geometry) :
    Nat→Nat→Nat→Bool
  | 0,_,_=>true
  | n+1,p,h=>R p && D p h && decide (h<4) &&
    match step g p h with
    | none=>true
    | some (q,th)=>R q && rayPrefixD D R g n q th

end HyperbolicBugma.GuardedScan

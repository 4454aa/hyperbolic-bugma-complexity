import QualEndpoint
import OuterLiveCore
import WeakOuter
import OuterActualStep
import OuterFirstCore
import OuterEndpoint
import OuterGraphStep
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.Physical
open HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.FastDistances HyperbolicBugma.HaloTransport HyperbolicBugma.Segments
open HyperbolicBugma.CarrierActions HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.RoomTransport HyperbolicBugma.ReadAudit HyperbolicBugma.NearTransport
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- The exact live state along an empty outer transport. Every stock
object and the goal remains identical throughout this model. -/
theorem OuterLive.qual_endResult {n : Nat} (D : TimerCutData n) (hn : 3≤n)
    {T U : Network} (hT : periodicReference=some T) (hU : buildPeriodic n=some U)
    (hQ : QualAll)
    {s : Game.State} (L : OuterLive D s) {i : Nat}
    (hcut : globalCut n s) (w : FastDistances.Walk (next U D.networkRoot) (special U) (4*L.p+L.h) i) :
    OuterResult D U s i := by
  have hl := hcut.resolve_right (by rw [L.carrier.status];decide)
  have C := L.canonicalCarrier
  have H := Eq.mp (congrArg (fun x => globalLiveCut n x=true) L.exactBoard) hl
  obtain ⟨E,hE,hstock,he⟩:=D.qual_outer_reached_cut hn hT hU hQ C H w
  change U.ports[E.networkRoot]! = 4*L.p+L.h at he
  exact Or.inr (Or.inl ⟨E,L.exactBoard.trans hE,hstock,i,by omega,by rwa [he]⟩)

end HyperbolicBugma.GlobalTransport

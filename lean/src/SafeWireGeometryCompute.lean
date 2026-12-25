import WireCertificateDirect
import QuickTransport
import SafeWireWordData
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin
set_option maxRecDepth 10000

def geometrySafeStep (A : Atlas) (gi u d : Nat) : Option Nat :=
  if geometryActionClear A gi u d then quickFastStep A (u/4) (u%4) d else none

def geometryWordRun (A : Atlas) (gi : Nat) (u : Nat) : List Nat→Option Nat
  | []=>some u
  | d::ds=> do
    let v ← geometrySafeStep A gi u d
    geometryWordRun A gi v ds

def geometryWordCheck (A : Atlas) (P : Array Nat) (c : SafeWireWord) : Bool :=
  match ownerGroup c.src with
  | none=>false
  | some gi=>geometryWordRun A gi P[c.src]! c.dirs == some P[c.dst]!

def safeWireGeometryCheck : Bool :=
  let A:=periodicAtlas 4
  match buildThin A with
  | none=>false
  | some T=>safeWireWords.all (geometryWordCheck A T.ports)
end HyperbolicBugma.GlobalTransport

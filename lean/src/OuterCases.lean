import OuterCaseComputeCore
import PeriodicParkedCore
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomTransport
set_option maxHeartbeats 1000000
/-- The only possibilities needed by the real one-heart forward, reverse,
side and terminal transitions. All predicates are exact geometric tests,
not assumptions about a transition's observed result. -/
inductive WorldActionCase (n : Nat) (F : Frame) (d : Fin 4) : Prop where
  | phantom : ((nextFrame F 0).c0∉periodicMap n ∨
      ¬goalFree F.c0 ∨ ¬goalFree (nextFrame F 0).c0) → WorldActionCase n F d
  | missing : (nextFrame F d.val).c0∉periodicMap n → WorldActionCase n F d
  | attack : (nextFrame F d.val).c0=goalCells[0]! → WorldActionCase n F d
  | forwardBlocked : d.val=0 → ((nextFrame (nextFrame F 0) 0).c0∉periodicMap n ∨
      (nextFrame (nextFrame F 0) 0).c0=goalCells[0]!) → WorldActionCase n F d
  | noTarget : d.val≠0 → worldFree (parkedN n) (nextFrame F d.val).c0 →
      (nextFrame (nextFrame F d.val) 0).c0∉periodicMap n → WorldActionCase n F d
  | forward : d.val=0 → (nextFrame (nextFrame F 0) 0).c0∈periodicMap n →
      worldFree (parkedN n) (nextFrame (nextFrame F 0) 0).c0 →
      (worldFree (parkedN n) (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0 ∨
        (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0=goalCells[0]!) → WorldActionCase n F d
  | full : (∀ x∈wordPoints F d.val,worldFree (parkedN n) x) → WorldActionCase n F d

theorem WorldActionCase.toCore {n : Nat} {F : Frame} {d : Fin 4}
    (H : WorldActionCase n F d) : WorldActionCaseFor n (parkedN n) F d := by
  cases H with
  | phantom h=>exact WorldActionCaseFor.phantom h
  | missing h=>exact WorldActionCaseFor.missing h
  | attack h=>exact WorldActionCaseFor.attack h
  | forwardBlocked hd h=>exact WorldActionCaseFor.forwardBlocked hd h
  | noTarget hd hq hb=>exact WorldActionCaseFor.noTarget hd hq hb
  | forward hd hm hb hc=>exact WorldActionCaseFor.forward hd hm hb hc
  | full h=>exact WorldActionCaseFor.full h

theorem WorldActionCase.ofCore {n : Nat} {F : Frame} {d : Fin 4}
    (H : WorldActionCaseFor n (parkedN n) F d) : WorldActionCase n F d := by
  cases H with
  | phantom h=>exact WorldActionCase.phantom h
  | missing h=>exact WorldActionCase.missing h
  | attack h=>exact WorldActionCase.attack h
  | forwardBlocked hd h=>exact WorldActionCase.forwardBlocked hd h
  | noTarget hd hq hb=>exact WorldActionCase.noTarget hd hq hb
  | forward hd hm hb hc=>exact WorldActionCase.forward hd hm hb hc
  | full h=>exact WorldActionCase.full h

theorem directionClass_sound {n : Nat} {F : Frame} {d : Fin 4}
    (h : directionClass (periodicAtlas n) (parkedN n) F d=true) : WorldActionCase n F d :=
  WorldActionCase.ofCore (directionClass_sound_for h)
end HyperbolicBugma.GlobalTransport

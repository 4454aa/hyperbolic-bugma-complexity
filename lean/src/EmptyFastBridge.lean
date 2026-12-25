import TransportAudit
import RoomTheorems

namespace HyperbolicBugma.EmptyFastBridge
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Game
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep

theorem contacts_canonical : canonical 1 touched1 = events1 := by native_decide

/-- In an atlas with the independently checked exact point index, the
    lightweight pose rule is the local rule's poseStep, with identical
    wall/hero collision predicates. -/
def atlasGeometry (T : Atlas) : Geometry :=
  ⟨T.rows,fun p port h k => if k != 1 then none else some (eventsAt T.rows p port h)⟩

theorem events_cells (rs : Array Row) (p port h : Nat) :
    (eventsAt rs p port h).map Event.cell =
      events1.map (fun e => centerIndex rs (baseTransform rs[p]! port h e.center)) := by
  unfold eventsAt
  rw [contacts_canonical,List.map_map]
  simp [Function.comp_def,List.map_map]

theorem contacts_eq (T : Atlas) (p port h : Nat)
    (hindex : ∀ x,centerIndex T.rows x = T.index.get? x) :
    (eventsAt T.rows p port h).map Event.cell =
      events1.map (fun e => T.index.get? (baseTransform T.rows[p]! port h e.center)) := by
  rw [events_cells]
  simp only [hindex]

theorem step_at (T : Atlas) {p d : Nat} (hp : p<T.rows.size) :
    step (atlasGeometry T) p d =
      (T.rows[p]!.links[d]!).map (fun q => (q,(d+T.rows[p]!.orient[d]!)%4)) := by
  unfold step atlasGeometry
  simp [Array.getElem?_eq_getElem hp,getElem!_pos T.rows p hp,bind,Option.bind,Pure.pure]
  cases he : T.rows[p].links[d]?.getD default <;> simp [he,Option.map]

theorem poseStep_fast (T : Atlas) (p h d : Nat) (hp : p<T.rows.size)
    (hq : ∀ q ∈ T.rows[p]!.links, ∀ k, q=some k → k<T.rows.size)
    (hlinks : T.rows[p]!.links.length=4) (hh : h<4) (hd : d<4)
    (hindex : ∀ x,centerIndex T.rows x=T.index.get? x) :
    (poseStep (atlasGeometry T) p h d).map (fun v=>4*v.1+v.2)=fastStep T p h d := by
  unfold poseStep fastStep
  dsimp only
  rw [step_at T hp]
  cases he : T.rows[p]!.links[(h+d)%4]! with
  | none => rfl
  | some q =>
    have hpo : (h+d)%4<T.rows[p]!.links.length := by rw [hlinks]; omega
    have hm : some q∈T.rows[p]!.links := by
      rw [←he,getElem!_pos (T.rows[p]!.links) ((h+d)%4) hpo]
      exact List.getElem_mem hpo
    have hqb := hq _ hm q rfl
    simp only [Option.map_some,bind,Option.bind,Option.map]
    try dsimp only
    have hn : (((h+d)%4+T.rows[p]!.orient[(h+d)%4]!)%4+4-d)%4 =
        (h+T.rows[p]!.orient[(h+d)%4]!)%4 := by omega
    rw [hn,step_at T hp]
    cases ha : T.rows[p]!.links[h]! with
    | none => rfl
    | some a =>
      simp only [Option.map_some,bind,Option.bind,Option.map]
      try dsimp only
      rw [step_at T hqb]
      cases hb : T.rows[q]!.links[(h+T.rows[p]!.orient[(h+d)%4]!)%4]! with
      | none => rfl
      | some b =>
        simp only [Option.map_some,bind,Option.bind,Option.map]
        try dsimp only
        have hc (xs : List Event) : xs.any (fun e=>match e.cell with | none=>true | some i=>i != a && i==q) =
            (xs.map Event.cell).any (fun e=>match e with | none=>true | some i=>i != a && i==q) := by
          rw [List.any_map]
          rfl
        simp only [atlasGeometry]
        have hcc := hc (eventsAt T.rows p ((h+d)%4) h)
        rw [contacts_eq T p ((h+d)%4) h hindex] at hcc
        let B : Bool := (eventsAt T.rows p ((h+d)%4) h).any (fun e=>match e.cell with | none=>true | some i=>i != a && i==q)
        let C : Bool := (events1.map (fun e=>T.index.get? (baseTransform T.rows[p]! ((h+d)%4) h e.center))).any
          (fun e=>match e with | none=>true | some i=>i != a && i==q)
        have hBC : B=C := hcc
        let nh := (h+T.rows[p]!.orient[(h+d)%4]!)%4
        change (if (decide (d%2=1) && B)=true then none else some (q,nh)).map (fun v=>4*v.1+v.2) =
          if d%2=1 then if C=true then none else some (4*q+nh) else some (4*q+nh)
        rw [hBC]
        by_cases hodd : d%2=1
        · cases hC : C <;> simp [hodd,hC]
        · simp [hodd]

end HyperbolicBugma.EmptyFastBridge

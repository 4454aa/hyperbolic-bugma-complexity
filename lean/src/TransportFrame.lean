import TransportAudit
import AtlasFrame
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep HyperbolicBugma.GlobalGeometry

def mapPose (f : Nat→Nat) (p : Nat) := 4*f (p/4)+p%4

theorem mapPose_eq (f : Nat→Nat) (p h : Nat) (hh : h<4) : mapPose f (4*p+h)=4*f p+h := by
  unfold mapPose
  rw [show (4*p+h)/4=p by omega,show (4*p+h)%4=h by omega]

def blockedContact (a q : Nat) : Option Nat→Bool
  | none=>true
  | some i=>i != a && i==q

theorem contact_map {f : Nat→Nat} (hf : ∀ x y,f x=f y→x=y) (a q : Nat) (o : Option Nat) :
    blockedContact (f a) (f q) (o.map f)=blockedContact a q o := by
  cases o with
  | none=>rfl
  | some i=>
    have he (x y : Nat) : (f x==f y)=(x==y) := by
      by_cases h : x=y
      · simp [h]
      · have h' : f x≠f y := fun hxy=>h (hf x y hxy)
        have hx : (x==y)=false := by simpa using h
        have hy : (f x==f y)=false := by simpa using h'
        rw [hx,hy]
    simp [blockedContact,he,bne]

/-- Exact one-heart empty transport commutes with a local address/frame
isomorphism. The hypotheses concern only the tested links in the source,
possible target, and the actual three sweep contacts. -/
theorem fastStep_commutes {T U : Atlas} {f : Nat→Nat} {p h d : Nat}
    (hf : ∀ x y,f x=f y→x=y)
    (hlinks : ∀ i<4,U.rows[f p]!.links[i]! = (T.rows[p]!.links[i]!).map f)
    (horient : ∀ i<4,U.rows[f p]!.orient[i]! = T.rows[p]!.orient[i]!)
    (htarget : ∀ q, T.rows[p]!.links[(h+d)%4]! = some q →
      ∀ i<4,U.rows[f q]!.links[i]! = (T.rows[q]!.links[i]!).map f)
    (hcontacts : ∀ e∈events1,
      U.index.get? (baseTransform U.rows[f p]! ((h+d)%4) h e.center) =
        (T.index.get? (baseTransform T.rows[p]! ((h+d)%4) h e.center)).map f)
    (hh : h<4) : fastStep U (f p) h d = (fastStep T p h d).map (mapPose f) := by
  unfold fastStep
  dsimp only
  rw [hlinks ((h+d)%4) (by omega),horient ((h+d)%4) (by omega),hlinks h hh]
  cases hq : T.rows[p]!.links[(h+d)%4]! with
  | none=>rfl
  | some q=>
    simp only [bind,Option.bind,Option.map]
    try dsimp only
    cases ha : T.rows[p]!.links[h]! with
    | none=>rfl
    | some a=>
      simp only [bind,Option.bind,Option.map]
      try dsimp only
      let nh := (h+T.rows[p]!.orient[(h+d)%4]!)%4
      rw [htarget q hq ((h+T.rows[p]!.orient[(h+d)%4]!)%4) (by omega)]
      cases hb : T.rows[q]!.links[(h+T.rows[p]!.orient[(h+d)%4]!)%4]! with
      | none=>rfl
      | some b=>
        simp only [bind,Option.bind,Option.map]
        try dsimp only
        have hc : (events1.map (fun e=>U.index.get? (baseTransform U.rows[f p]! ((h+d)%4) h e.center)))=
          (events1.map (fun e=>T.index.get? (baseTransform T.rows[p]! ((h+d)%4) h e.center))).map (Option.map f) := by
          rw [List.map_map]
          exact List.map_congr_left hcontacts
        rw [hc]
        have ha' (xs : List (Option Nat)) : (xs.map (Option.map f)).any (blockedContact (f a) (f q))=xs.any (blockedContact a q) := by
          rw [List.any_map]
          congr 1
          funext x
          exact contact_map hf a q x
        let cs := events1.map fun e=>T.index.get? (baseTransform T.rows[p]! ((h+d)%4) h e.center)
        change (if d%2=1 then
          if ((cs.map (Option.map f)).any (blockedContact (f a) (f q)))=true then none else some (4*f q+nh) else some (4*f q+nh)) =
          (if d%2=1 then if cs.any (blockedContact a q)=true then none else some (4*q+nh) else some (4*q+nh)).map (mapPose f)
        rw [ha']
        have hp := mapPose_eq f q nh (by unfold nh; omega)
        by_cases hd : d%2=1
        · simp only [hd,if_true]
          by_cases hblock : cs.any (blockedContact a q)=true
          · simp [hblock,Option.map]
          · simp [hblock,Option.map,hp]
        · simp [hd,Option.map,hp]


end HyperbolicBugma.GlobalTransport

import RestrictedGroup
import FullAtlasGeometry
namespace HyperbolicBugma.RestrictedEvents
open HyperbolicBugma.FullState HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedGroup HyperbolicBugma
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.RoomSweep
open HyperbolicBugma.FullAtlasGeometry

def EventSafe (n:Nat) (e:Game.Event) : Prop :=
  (∀ q,e.cell=some q→q<n) ∧ (∀ h,e.port=some h→h<4)

def SweepSafe (g:Game.Geometry) : Prop :=
  ∀ p d h k es,g.sweep p d h k=some es→∀ ev∈es,EventSafe g.rows.size ev

def fullEvent (n:Nat) (e:Game.Event) : FullRules.Event n :=
  ⟨e.cell.bind (fun q=>if hq:q<n then some ⟨q,hq⟩ else none),e.port.map face,e.rank,e.rankEnd⟩

theorem event_roundtrip {n:Nat} {e:Game.Event} (H:EventSafe n e) :
    forgetEvent (fullEvent n e)=e := by
  rcases e with ⟨c,p,r,z⟩
  cases hc:c with
  | none=>
    cases p with
    | none=>rfl
    | some h=>
      have hh:=H.2 h rfl
      simp [forgetEvent,fullEvent,face,Nat.mod_eq_of_lt hh]
  | some q=>
    have hq:=H.1 q hc
    cases p with
    | none=>simp [forgetEvent,fullEvent,hq]
    | some h=>
      have hh:=H.2 h rfl
      simp [forgetEvent,fullEvent,hq,face,Nat.mod_eq_of_lt hh]

theorem sweep_roundtrip {g:Game.Geometry} (Hg:SweepSafe g)
    (p:Fin g.rows.size) (d h:Facing) (k:Nat) {es:List Game.Event}
    (H:g.sweep p.val d.val h.val k=some es) :
    ((adaptGeometry g).sweep p d h k).map forgetEvent=es := by
  change (((g.sweep p.val d.val h.val k).getD []).map (fullEvent g.rows.size)).map forgetEvent=es
  rw [H,List.map_map]
  simp only [Option.getD_some]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map]
    exact event_roundtrip (Hg _ _ _ _ es H _ (List.getElem_mem h2))

theorem contacts_safe (rows:Array Row) (es:List CanonicalEvent) (p port h:Nat) :
    ∀ ev∈LongLock.contacts rows es p port h,EventSafe rows.size ev := by
  intro ev hev
  unfold LongLock.contacts at hev
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hev
  obtain ⟨e,he,hce⟩:=List.mem_map.mp hc
  subst c
  refine ⟨?_,?_⟩
  · intro q hq
    change centerIndex rows (baseTransform rows[p]! port h e.center)=some q at hq
    unfold centerIndex at hq
    exact List.mem_range.mp (List.mem_of_find?_eq_some hq)
  · intro q hq
    dsimp only at hq
    cases he: centerIndex rows (baseTransform rows[p]! port h e.center) with
    | none=>simp [he,bind,Option.bind] at hq
    | some i=>
      simp only [he,bind,Option.bind] at hq
      split at hq
      · contradiction
      · split at hq
        · simp only [Pure.pure,Option.some.injEq] at hq
          rw [←hq]
          exact Nat.mod_lt _ (by decide)
        · contradiction

theorem full_sweep_safe (fs:Array Physical.Frame) : SweepSafe (fullG fs) := by
  intro p d h k es H
  unfold fullG at H
  dsimp only at H
  split at H
  · simp only [Option.some.injEq] at H; subst es; exact contacts_safe _ _ _ _ _
  · split at H
    · simp only [Option.some.injEq] at H; subst es; exact contacts_safe _ _ _ _ _
    · contradiction

end HyperbolicBugma.RestrictedEvents

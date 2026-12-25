import OuterLogic
import WireCertificateDirect
import PeriodicAtlas
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomTransport
set_option maxHeartbeats 1000000

def worldFree (park : List Vec) (x : Vec) : Prop :=
  x∉park ∧ x≠goalCells[0]! ∧ x≠goalCells[1]!
def worldFreeB (park : List Vec) (x : Vec) : Bool :=
  !park.contains x && x != goalCells[0]! && x != goalCells[1]!

theorem worldFreeB_sound {park : List Vec} {x : Vec} (h : worldFreeB park x=true) : worldFree park x := by
  simp only [worldFreeB,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  refine ⟨?_,h.1.2,h.2⟩
  intro hm
  have H:=h.1.1
  rw [List.contains_iff_mem.mpr hm] at H
  contradiction

theorem worldFreeB_of_free {park : List Vec} {x : Vec} (h : worldFree park x) : worldFreeB park x=true := by
  obtain ⟨h1,h2,h3⟩:=h
  have h1' : park.contains x=false := by
    cases he : park.contains x with
    | false=>rfl
    | true=>exact False.elim (h1 (List.contains_iff_mem.mp he))
  unfold worldFreeB
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by rw [h1'];rfl,bne_iff_ne.mpr h2⟩,bne_iff_ne.mpr h3⟩

theorem worldFreeB_iff {park : List Vec} {x : Vec} : worldFreeB park x=true ↔ worldFree park x :=
  ⟨worldFreeB_sound,worldFreeB_of_free⟩

def goalFree (x : Vec) : Prop := x≠goalCells[0]! ∧ x≠goalCells[1]!
def goalFreeB (x : Vec) : Bool := x != goalCells[0]! && x != goalCells[1]!
theorem goalFreeB_iff {x : Vec} : goalFreeB x=true ↔ goalFree x := by
  simp [goalFreeB,goalFree,Bool.and_eq_true,bne_iff_ne]

/-- The only possibilities needed by the real one-heart forward, reverse,
side and terminal transitions. All predicates are exact geometric tests,
not assumptions about a transition's observed result. -/
inductive WorldActionCaseFor (n : Nat) (park : List Vec) (F : Frame) (d : Fin 4) : Prop where
  | phantom : ((nextFrame F 0).c0∉periodicMap n ∨
      ¬goalFree F.c0 ∨ ¬goalFree (nextFrame F 0).c0) → WorldActionCaseFor n park F d
  | missing : (nextFrame F d.val).c0∉periodicMap n → WorldActionCaseFor n park F d
  | attack : (nextFrame F d.val).c0=goalCells[0]! → WorldActionCaseFor n park F d
  | forwardBlocked : d.val=0 → ((nextFrame (nextFrame F 0) 0).c0∉periodicMap n ∨
      (nextFrame (nextFrame F 0) 0).c0=goalCells[0]!) → WorldActionCaseFor n park F d
  | noTarget : d.val≠0 → worldFree park (nextFrame F d.val).c0 →
      (nextFrame (nextFrame F d.val) 0).c0∉periodicMap n → WorldActionCaseFor n park F d
  | forward : d.val=0 → (nextFrame (nextFrame F 0) 0).c0∈periodicMap n →
      worldFree park (nextFrame (nextFrame F 0) 0).c0 →
      (worldFree park (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0 ∨
        (nextFrame (nextFrame (nextFrame F 0) 0) 0).c0=goalCells[0]!) → WorldActionCaseFor n park F d
  | full : (∀ x∈wordPoints F d.val,worldFree park x) → WorldActionCaseFor n park F d

/-- Use a reference atlas to cheaply classify a selected direction. The
phantom clause accepts only physically invalid sources. The two terminal
near-corridor exceptions are handled explicitly rather than approximated. -/
def directionClass (T : Atlas) (park : List Vec) (F : Frame) (d : Fin 4) : Bool :=
  let A:=(nextFrame F 0).c0
  let Q:=nextFrame F d.val
  let B:=nextFrame Q 0
  let C:=(nextFrame B 0).c0
  if !((T.index.get? A).isSome && goalFreeB F.c0 && goalFreeB A) then true
  else if !(worldFreeB park F.c0 && worldFreeB park A) then false
  else if !(T.index.get? Q.c0).isSome then true
  else if Q.c0==goalCells[0]! then true
  else if d.val==0 then
    !(T.index.get? B.c0).isSome || B.c0==goalCells[0]! ||
      (worldFreeB park B.c0 && (worldFreeB park C || C==goalCells[0]!))
  else if !(T.index.get? B.c0).isSome then worldFreeB park Q.c0
  else (wordPoints F d.val).all (worldFreeB park)

def directionClassAt (T : Atlas) (park : List Vec) (u : Nat) (ds : List Nat) : Bool :=
  ds.all (fun d=>directionClass T park (wordBase T (u/4) (u%4)) ⟨d%4,by omega⟩)

theorem directionClassAt_sound {T : Atlas} {park : List Vec} {u : Nat} {ds : List Nat}
    (h : directionClassAt T park u ds=true) {d : Fin 4} (hd : d.val∈ds) :
    directionClass T park (wordBase T (u/4) (u%4)) d=true := by
  have H:=List.all_eq_true.mp h d.val hd
  have he : (⟨d.val%4,by omega⟩ : Fin 4)=d:=Fin.ext (Nat.mod_eq_of_lt d.isLt)
  rwa [he] at H

theorem directionClass_sound_for {n : Nat} {park : List Vec} {F : Frame} {d : Fin 4}
    (h : directionClass (periodicAtlas n) park F d=true) : WorldActionCaseFor n park F d := by
  let A:=(nextFrame F 0).c0
  let Q:=nextFrame F d.val
  let B:=nextFrame Q 0
  let C:=(nextFrame B 0).c0
  let T:=periodicAtlas n
  have H := outer_logic (T.index.get? A).isSome (goalFreeB F.c0) (goalFreeB A)
    (worldFreeB park F.c0) (worldFreeB park A) (T.index.get? Q.c0).isSome
    (Q.c0==goalCells[0]!) (d.val==0) (T.index.get? B.c0).isSome
    (B.c0==goalCells[0]!) (worldFreeB park B.c0) (worldFreeB park C)
    (C==goalCells[0]!) (worldFreeB park Q.c0) ((wordPoints F d.val).all (worldFreeB park)) h
  have absent (x : Vec) (hx : (T.index.get? x).isSome=false) : x∉periodicMap n := by
    intro hm
    have hT:=(periodic_atlas_index n x).mpr hm
    change ((periodicAtlas n).index.get? x).isSome=false at hx
    rw [hx] at hT
    contradiction
  have noGoal (x : Vec) (hx : goalFreeB x=false) : ¬goalFree x := by
    intro hm
    have he:=goalFreeB_iff.mpr hm
    rw [hx] at he
    contradiction
  rcases H with H|H|H|H|H|H|H
  · apply WorldActionCaseFor.phantom
    exact H.imp (absent A) (Or.imp (noGoal F.c0) (noGoal A))
  · exact WorldActionCaseFor.missing (absent Q.c0 H)
  · exact WorldActionCaseFor.attack (beq_iff_eq.mp H)
  · obtain ⟨hd,hb⟩:=H
    have hzero:d.val=0:=beq_iff_eq.mp hd
    have hd':d=0:=Fin.ext hzero
    subst d
    exact WorldActionCaseFor.forwardBlocked rfl (hb.imp (absent B.c0) beq_iff_eq.mp)
  · obtain ⟨hd,hq,hb⟩:=H
    have hne:d.val≠0:=fun he=>by rw [he] at hd;contradiction
    exact WorldActionCaseFor.noTarget hne (worldFreeB_sound hq) (absent B.c0 hb)
  · obtain ⟨hd,hb,hfree,hstop⟩:=H
    have hzero:d.val=0:=beq_iff_eq.mp hd
    have hd':d=0:=Fin.ext hzero
    subst d
    exact WorldActionCaseFor.forward rfl ((periodic_atlas_index n _).mp hb)
      (worldFreeB_sound hfree) (hstop.imp worldFreeB_sound beq_iff_eq.mp)
  · exact WorldActionCaseFor.full (fun x hx=>worldFreeB_sound (List.all_eq_true.mp H x hx))

end HyperbolicBugma.GlobalTransport

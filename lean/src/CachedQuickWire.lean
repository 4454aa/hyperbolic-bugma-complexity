import QuickWordCertificate
import MemoLookup
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.MemoLookup
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
abbrev QueryMemo := Std.HashMap (Nat×Nat) Bool

def queryEval (A : Atlas) (k : Nat×Nat) : Bool := (queries A k.2).all (wordAllowed k.1)

def cachedQuickStep (A : Atlas) (m : QueryMemo) (gi u d : Nat) : Option Nat×QueryMemo :=
  let (ok,m'):=MemoLookup.get (queryEval A) m (gi,u)
  let b := decide (u<4*A.rows.size ∧ d<4) && ok &&
    (quickWordPoints A u d).all (fun x=>wordAllowed gi x && !parkedCells.contains x && x != goalCells[0]! && x != goalCells[1]!)
  (if b then quickFastStep A (u/4) (u%4) d else none,m')

theorem cached_step_spec {m : QueryMemo} (hm : Valid (queryEval (directPeriodicAtlas 4)) m) (gi u d : Nat) :
    (cachedQuickStep (directPeriodicAtlas 4) m gi u d).1=directSafeStep (directPeriodicAtlas 4) gi u d ∧
      Valid (queryEval (directPeriodicAtlas 4)) (cachedQuickStep (directPeriodicAtlas 4) m gi u d).2 := by
  have H:=MemoLookup.get_spec hm (gi,u)
  cases he : MemoLookup.get (queryEval (directPeriodicAtlas 4)) m (gi,u) with
  | mk b m'=>
    rw [he] at H
    simp only [Prod.fst,Prod.snd,queryEval] at H
    refine ⟨?_,?_⟩
    · rw [←quickDirectStep_eq]
      simp [cachedQuickStep,he,H.1,quickDirectStep,quickGeometryClear]
    · simpa [cachedQuickStep,he] using H.2

def cachedQuickRun (A : Atlas) (gi : Nat) : Nat→List Nat→QueryMemo→Option Nat×QueryMemo
  | u,[],m=>(some u,m)
  | u,d::ds,m=>
    let (v,m'):=cachedQuickStep A m gi u d
    match v with
    | none=>(none,m')
    | some q=>cachedQuickRun A gi q ds m'

theorem cached_run_spec {m : QueryMemo} (hm : Valid (queryEval (directPeriodicAtlas 4)) m)
    (gi u : Nat) (ds : List Nat) :
    (cachedQuickRun (directPeriodicAtlas 4) gi u ds m).1=directWordRun (directPeriodicAtlas 4) gi u ds ∧
      Valid (queryEval (directPeriodicAtlas 4)) (cachedQuickRun (directPeriodicAtlas 4) gi u ds m).2 := by
  induction ds generalizing u m with
  | nil=>exact ⟨rfl,hm⟩
  | cons d ds ih=>
    have h:=cached_step_spec hm gi u d
    cases he : cachedQuickStep (directPeriodicAtlas 4) m gi u d with
    | mk v m'=>
      rw [he] at h
      simp only [Prod.fst,Prod.snd] at h
      cases hv : v with
      | none=>simp [cachedQuickRun,he,hv,directWordRun,←h.1,Option.bind,h.2]
      | some q=>simpa [cachedQuickRun,he,hv,directWordRun,←h.1,Option.bind] using ih h.2 q

def cachedQuickWord (A : Atlas) (P : Array Nat) (c : SafeWireWord) (m : QueryMemo) : Bool×QueryMemo :=
  match ownerGroup c.src with
  | none=>(false,m)
  | some gi=>let (v,m'):=cachedQuickRun A gi P[c.src]! c.dirs m; (v==some P[c.dst]!,m')

theorem cached_word_spec {m : QueryMemo} (hm : Valid (queryEval (directPeriodicAtlas 4)) m)
    (P : Array Nat) (c : SafeWireWord) :
    (cachedQuickWord (directPeriodicAtlas 4) P c m).1=directWordCheck (directPeriodicAtlas 4) P c ∧
    Valid (queryEval (directPeriodicAtlas 4)) (cachedQuickWord (directPeriodicAtlas 4) P c m).2 := by
  unfold cachedQuickWord directWordCheck
  cases h : ownerGroup c.src with
  | none=>exact ⟨rfl,hm⟩
  | some gi=>
    have H:=cached_run_spec hm gi P[c.src]! c.dirs
    cases he : cachedQuickRun (directPeriodicAtlas 4) gi P[c.src]! c.dirs m with
    | mk v m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [he,H.1,H.2]

def cachedQuickWords (A : Atlas) (P : Array Nat) : List SafeWireWord→QueryMemo→Bool
  | [],_=>true
  | c::cs,m=>let (ok,m'):=cachedQuickWord A P c m; ok && cachedQuickWords A P cs m'

theorem cached_words_eq {m : QueryMemo} (hm : Valid (queryEval (directPeriodicAtlas 4)) m)
    (P : Array Nat) (cs : List SafeWireWord) :
    cachedQuickWords (directPeriodicAtlas 4) P cs m=cs.all (directWordCheck (directPeriodicAtlas 4) P) := by
  induction cs generalizing m with
  | nil=>rfl
  | cons c cs ih=>
    have H:=cached_word_spec hm P c
    cases he : cachedQuickWord (directPeriodicAtlas 4) P c m with
    | mk q m'=>
      rw [he] at H
      simp only [Prod.fst,Prod.snd] at H
      simp [cachedQuickWords,he,H.1,ih H.2]

def cachedQuickWireChecked : Bool :=
  let A:=directPeriodicAtlas 4
  match directPorts A with
  | none=>false
  | some P=>cachedQuickWords A P safeWireWords ∅

theorem cached_quick_wire_eq : cachedQuickWireChecked=directWireCertificateChecked := by
  unfold cachedQuickWireChecked directWireCertificateChecked
  dsimp only
  cases h : directPorts (directPeriodicAtlas 4) with
  | none=>rfl
  | some P=>exact cached_words_eq (empty_valid _) P safeWireWords
end HyperbolicBugma.GlobalTransport

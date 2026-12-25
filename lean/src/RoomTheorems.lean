import RoomTransport
namespace HyperbolicBugma.RoomTheorems
set_option maxRecDepth 7000
set_option maxHeartbeats 5000000
open HyperbolicBugma.Game HyperbolicBugma.RoomTransport
open HyperbolicBugma.LocalGeometry

/-- Replaying the verifier's single transition must distinguish a dead/
blocked move from a live configuration. -/
def compareStep (g : Geometry) (z : Option State) (p : Option (Nat × Nat)) : Except String Bool :=
  match z,p with
  | none, none => .ok false
  | some t, none => if t.status==2 then .ok false else .error "unexpected live pose"
  | some t, some (q,h) => if checkPose g t q h then .ok true else .error s!"wrong live pose, {repr t}"
  | none, some _ => .error "pose-step wrong"

def localContract (g : Geometry) (z : Option State) (p : Option (Nat × Nat)) (live : Bool) : Prop :=
  match live with
  | true => ∃ t q h, z = some t ∧ p = some (q,h) ∧ fixture g q h = some t ∧ finish g t = t
  | false => p = none ∧ (z=none ∨ ∃ t, z=some t ∧ t.status=2)

theorem goodPose_sound {g : Geometry} {t : State} {q h : Nat}
    (hc : checkPose g t q h=true) : fixture g q h=some t ∧ finish g t=t := by
  unfold checkPose at hc
  cases he : fixture g q h with
  | none => simp [he] at hc
  | some u =>
    have hh : finish g t=u ∧ t=u := by simpa [he] using hc
    exact ⟨by simp [hh.2],hh.1.trans hh.2.symm⟩

theorem compareStep_sound {g : Geometry} {z : Option State} {p : Option (Nat × Nat)} {b : Bool}
    (hc : compareStep g z p = .ok b) : localContract g z p b := by
  cases z with
  | none =>
    cases p with
    | none => simp [compareStep] at hc
              subst b; simp [localContract]
    | some v => rcases v with ⟨q,h⟩; simp [compareStep] at hc
  | some t =>
    cases p with
    | none =>
      by_cases ht : t.status=2
      · simp [compareStep,ht] at hc
        subst b; simp [localContract,ht]
      · simp [compareStep,ht] at hc
    | some v =>
      rcases v with ⟨q,h⟩
      by_cases ht : checkPose g t q h=true
      · simp [compareStep,ht] at hc
        obtain ⟨hf,he⟩ := goodPose_sound ht
        subst b
        exact ⟨t,q,h,rfl,rfl,hf,he⟩
      · simp [compareStep,ht] at hc

/-- The checked initial board and both sides of the one-move comparison
are explicitly returned as a proposition. On success the complete output
equals the next canonical fixture, not merely its player location. -/
def maskContract (s : Stencil) (m : Nat) (live : Bool) : Prop :=
  let g := geometryOf (maskFrames s m)
  ∃ initial z, fixture g 0 s.h=some initial ∧
    transition g initial s.d=.ok z ∧
    localContract g z (poseStep g 0 s.h s.d) live

theorem goodMask_sound {s : Stencil} {m : Nat} {live : Bool}
    (hc : goodMask s m = .ok live) : maskContract s m live := by
  let g := geometryOf (maskFrames s m)
  change (do
    let some initial := fixture g 0 s.h | throw "invalid fixture"
    let z ← transition g initial s.d
    compareStep g z (poseStep g 0 s.h s.d)) = .ok live at hc
  unfold maskContract
  change ∃ initial z, fixture g 0 s.h=some initial ∧ transition g initial s.d=.ok z ∧
    localContract g z (poseStep g 0 s.h s.d) live
  cases hi : fixture g 0 s.h with
  | none => simp [hi] at hc
  | some initial =>
    cases ht : transition g initial s.d with
    | error msg => simp [hi,ht] at hc; change Except.error msg = Except.ok live at hc; contradiction
    | ok z =>
      have hh : compareStep g z (poseStep g 0 s.h s.d)=.ok live := by simpa [hi,ht] using hc
      exact ⟨initial,z,rfl,ht,compareStep_sound hh⟩

theorem mask_contract {s : Stencil} (hs : s ∈ stencils) {m : Nat}
    (hm : m < 2^(extra s).length) : ∃ live, goodMask s m=.ok live ∧ maskContract s m live := by
  obtain ⟨b,hb⟩ := mask_is_defined hs hm
  exact ⟨b,hb,goodMask_sound hb⟩

/-- Independently check all inclusion-comparable pairs of masks. The
cached results are not part of the certificate: goodMask is recomputed in
Lean before any pair is examined. -/
def openedPairCheck (m n : Nat) (rm rn : Except String Bool) : Bool :=
  match rm,rn with
  | .ok b,.ok c => !(m ||| n == n && b) || c
  | _,_ => false

def checkAllMonotone : Bool :=
  stencils.all fun s =>
    let ns := List.range (2^(extra s).length)
    let rs := ns.map (goodMask s)
    ns.all fun m => ns.all fun n => openedPairCheck m n rs[m]! rs[n]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem monotone_check : checkAllMonotone=true := by native_decide

theorem mask_monotonicity {s : Stencil} (hs : s ∈ stencils) {m n : Nat}
    (hm : m < 2^(extra s).length) (hn : n < 2^(extra s).length)
    (hsub : m ||| n = n) (hlive : goodMask s m=.ok true) :
    goodMask s n=.ok true := by
  have h := List.all_eq_true.mp (show checkAllMonotone=true from monotone_check) s hs
  have h' := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  have h'' := List.all_eq_true.mp h' n (List.mem_range.mpr hn)
  have hmmap : m < ((List.range (2^(extra s).length)).map (goodMask s)).length := by simpa using hm
  have hnmap : n < ((List.range (2^(extra s).length)).map (goodMask s)).length := by simpa using hn
  have hp : openedPairCheck m n (goodMask s m) (goodMask s n)=true := by
    simpa [hm,hn] using h''
  unfold openedPairCheck at hp
  rw [hlive] at hp
  cases hc : goodMask s n with
  | error msg => simp [hc] at hp
  | ok c =>
    have hct : c=true := by simpa [hc,hsub] using hp
    simp [hct]

theorem survived_superset {s : Stencil} (hs : s ∈ stencils) {m n : Nat}
    (hm : m < 2^(extra s).length) (hn : n < 2^(extra s).length)
    (hsub : m ||| n = n) (hlive : goodMask s m=.ok true) :
    maskContract s n true :=
  goodMask_sound (mask_monotonicity hs hm hn hsub hlive)

end HyperbolicBugma.RoomTheorems

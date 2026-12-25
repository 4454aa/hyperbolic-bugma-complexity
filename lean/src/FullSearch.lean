import FullRules
import SpaceBound
import Segments

/-! A deterministic bounded-space reachability decision procedure using the
exact stable-state encoding, not the original BFS implementation. It scans
candidate winning states by numeric counters and uses recursive midpoint
reachability. The geometry provider remains a separate explicit input. -/
namespace HyperbolicBugma.FullSearch
open HyperbolicBugma HyperbolicBugma.FullState HyperbolicBugma.FullRules
open HyperbolicBugma.SpaceBound HyperbolicBugma.SpaceBound.Divide

def encodedEdge {n : Nat} (g : Geometry n) (a b : Fin (stateBound n)) : Bool :=
  edgeBool g (stableDecode a) (stableDecode b)

def checkWin {n : Nat} (g : Geometry n) (s : State n) : Bool :=
  existsBelow (fun t =>
    if ht : t<stateBound n then
      (stableDecode ⟨t,ht⟩).terminal==1 &&
      checkReach (encodedEdge g) (bits n) (stableCode s) ⟨t,ht⟩
    else false) (stateBound n)

def winnable {n : Nat} (g : Geometry n) (s : State n) : Prop :=
  ∃ t : State n, t.terminal=1 ∧ ∃ xs, HyperbolicBugma.Path (edge g) s t xs

theorem listPath_to_segment {α : Type} {R : α → α → Prop} {s t : α}
    {xs : List α} (h : HyperbolicBugma.Path R s t xs) :
    Segments.Path R s t (xs.length-1) := by
  induction h with
  | nil s => exact Segments.Path.nil s
  | @cons s u t xs he hp ih =>
    have hx : xs≠[] := hp.nonempty
    have hp : xs.length>0 := by
      cases xs with
      | nil => contradiction
      | cons => simp
    have hlen : (s::xs).length-1 = (xs.length-1)+1 := by simp; omega
    rw [hlen]
    exact Segments.Path.cons he ih

theorem segment_to_listPath {α : Type} {R : α → α → Prop} {s t : α} {k : Nat}
    (h : Segments.Path R s t k) : ∃ xs, HyperbolicBugma.Path R s t xs := by
  induction h with
  | nil s => exact ⟨[s],HyperbolicBugma.Path.nil s⟩
  | @cons s u t k he hp ih =>
    obtain ⟨xs,hxs⟩ := ih
    exact ⟨s::xs,HyperbolicBugma.Path.cons he hxs⟩

theorem encodedEdge_code {n : Nat} (g : Geometry n) (s t : State n) :
    encodedEdge g (stableCode s) (stableCode t)=true ↔ edge g s t := by
  simpa [encodedEdge,stableDecode_encode] using edgeBool_correct g s t

theorem codePath {n : Nat} (g : Geometry n) {s t : State n} {k : Nat}
    (h : Segments.Path (edge g) s t k) :
    Segments.Path (fun a b => encodedEdge g a b=true) (stableCode s) (stableCode t) k := by
  induction h with
  | nil s => exact Segments.Path.nil _
  | cons he hp ih => exact Segments.Path.cons ((encodedEdge_code g _ _).2 he) ih

theorem decodePath {n : Nat} (g : Geometry n) {a b : Fin (stateBound n)} {k : Nat}
    (h : Segments.Path (fun u v => encodedEdge g u v=true) a b k) :
    Segments.Path (edge g) (stableDecode a) (stableDecode b) k := by
  induction h with
  | nil s => exact Segments.Path.nil _
  | cons he hp ih =>
    exact Segments.Path.cons ((edgeBool_correct g _ _).1 he) ih

theorem checkWin_sound_complete {n : Nat} (g : Geometry n) (s : State n) :
    checkWin g s=true ↔ winnable g s := by
  unfold checkWin
  rw [existsBelow_spec]
  constructor
  · rintro ⟨c,hc,hcheck⟩
    let t : Fin (stateBound n) := ⟨c,hc⟩
    have H : (stableDecode t).terminal=1 ∧
        checkReach (encodedEdge g) (bits n) (stableCode s) t=true := by
      simpa [hc,t] using hcheck
    have hR := (checkReach_correct (encodedEdge g) (bits n) (stableCode s) t).1 H.2
    obtain ⟨k,hk,hpath⟩ := (reach_iff_path _ _ _).1 hR
    have hp := decodePath g hpath
    rw [stableDecode_encode] at hp
    obtain ⟨xs,hxs⟩ := segment_to_listPath hp
    exact ⟨stableDecode t,H.1,xs,hxs⟩
  · rintro ⟨t,ht,xs,hpath⟩
    obtain ⟨ys,hy,hn,hlen⟩ := encoded_path_bound hpath
    have hseg := codePath g (listPath_to_segment hy)
    have hR := (reach_iff_path (bits n) (stableCode s) (stableCode t)).2
      ⟨ys.length-1,Nat.le_of_lt hlen,hseg⟩
    have hc := (checkReach_correct (encodedEdge g) (bits n) (stableCode s) (stableCode t)).2 hR
    refine ⟨(stableCode t).val,(stableCode t).isLt,?_⟩
    simpa [(stableCode t).isLt,stableDecode_encode,ht,hc]

/-- At most 8n+6 bits per state, and a polynomial size stack for the
recursive midpoint search. This concerns the search control only; the
edge/geometry computation requires its own scratch-space analysis. -/
theorem search_stack_bound (n depth : Nat) (h : depth≤bits n+1) :
    ((2^(bits n))*(2^(bits n))*(2^(bits n))*2)^depth
      ≤2^((3*(bits n)+1)*(bits n+1)) :=
  stackCapacity (bits n) depth h

end HyperbolicBugma.FullSearch

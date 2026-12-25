import ExtendedAllowed
import WireCertificateDirect
import QuickTransport
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalTransport.Thin
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Full geometric safety certificate at a chosen relative direction in
the reference atlas. All queried wall positions are included in the
chart test, even when no cell is present there. -/
def refActionClear (A : Atlas) (gi u d : Nat) : Bool :=
  decide (u<4*A.rows.size ∧ d<4) &&
    (queries A u).all (extendedAllowed gi) &&
    (wordPoints (wordBase A (u/4) (u%4)) (d%4)).all
      (fun x=>extendedAllowed gi x && !parkedCells.contains x &&
        x != goalCells[0]! && x != goalCells[1]!)

def refSafeStep (A : Atlas) (gi u d : Nat) : Option Nat :=
  if refActionClear A gi u d then quickFastStep A (u/4) (u%4) d else none

def refWordRun (A : Atlas) (gi : Nat) (u : Nat) : List Nat→Option Nat
  | []=>some u
  | d::ds=> do
    let v ← refSafeStep A gi u d
    refWordRun A gi v ds

inductive RefActionPath (kind : WindowKind) : Nat→Nat→Nat→Prop where
  | nil (u : Nat) : RefActionPath kind u u 0
  | cons {u v w d k : Nat}
      (hu : u<4*refAtlas.rows.size) (hd : d<4)
      (hq : ∀ x∈queries refAtlas u,kind.query x)
      (hw : ∀ x∈wordPoints (wordBase refAtlas (u/4) (u%4)) (d%4),
        kind.query x ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]!)
      (hs : fastStep refAtlas (u/4) (u%4) d=some v)
      (tail : RefActionPath kind v w k) : RefActionPath kind u w (k+1)

theorem refSafeStep_sound {kind : WindowKind} {gi u d v : Nat}
    (hg : gi∈repClass kind) (hs : refSafeStep refAtlas gi u d=some v) :
    u<4*refAtlas.rows.size ∧ d<4 ∧
    (∀ x∈queries refAtlas u,kind.query x) ∧
    (∀ x∈wordPoints (wordBase refAtlas (u/4) (u%4)) (d%4),
      kind.query x ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]!) ∧
    fastStep refAtlas (u/4) (u%4) d=some v := by
  unfold refSafeStep at hs
  split at hs
  · rename_i hc
    unfold refActionClear at hc
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
    refine ⟨hc.1.1.1,hc.1.1.2,?_,?_,?_⟩
    · intro x hx
      exact extended_allowed_query hg (List.all_eq_true.mp hc.1.2 x hx)
    · intro x hx
      have he:=List.all_eq_true.mp hc.2 x hx
      simp only [Bool.and_eq_true,bne_iff_ne] at he
      have hn : x∉parkedCells := by
        intro hm
        have hb : parkedCells.contains x=true:=List.contains_iff_mem.mpr hm
        have hh:=he.1.1.2
        simp [hb] at hh
        exact hh hm
      exact ⟨extended_allowed_query hg he.1.1.1,hn,he.1.2,he.2⟩
    · rwa [quick_fast_eq refAtlas (u/4) (u%4) d (by omega)] at hs
  · contradiction

theorem refWordRun_sound {kind : WindowKind} {gi : Nat} (hg : gi∈repClass kind)
    {ds : List Nat} {u v : Nat} (h : refWordRun refAtlas gi u ds=some v) :
    RefActionPath kind u v ds.length := by
  induction ds generalizing u with
  | nil=>
    simp [refWordRun] at h
    subst v;exact RefActionPath.nil _
  | cons d ds ih=>
    simp only [refWordRun] at h
    cases hs : refSafeStep refAtlas gi u d with
    | none=>simp [hs,Option.bind] at h
    | some q=>
      have h':refWordRun refAtlas gi q ds=some v:=by simpa [hs,Option.bind] using h
      obtain ⟨hu,hd,hq,hw,hfast⟩:=refSafeStep_sound hg hs
      exact RefActionPath.cons hu hd hq hw hfast (ih h')
end HyperbolicBugma.GlobalTransport

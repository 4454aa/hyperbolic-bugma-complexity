import LongLockLogicCore
import FrameRuns

namespace HyperbolicBugma.StockView
open HyperbolicBugma.Game HyperbolicBugma.LongLock HyperbolicBugma.LongLockLogic
open HyperbolicBugma.WriteFrame HyperbolicBugma.DamageFrame
open HyperbolicBugma.PushFrame (heading)

attribute [local irreducible] longGeometry longRows inventory cleanInventory core cells tails cutPoses

private theorem bind_some {A B : Type} {o : Option A} {f : A→Option B} {v : B}
    (h : o.bind f=some v) : ∃ a, o=some a ∧ f a=some v := by
  cases o with
  | none => contradiction
  | some a => exact ⟨a,rfl,h⟩

private theorem strip_guard {A : Type} {c : Prop} [Decidable c] {o : Option A} {v : A}
    (h : (if c then none else o)=some v) : o=some v := by
  by_cases hc : c
  · rw [if_pos hc] at h; contradiction
  · rwa [if_neg hc] at h

/-- The returned stock is not an invented logical record: it is exactly
    the residual list extracted from the original local state. -/
theorem return_entities {r t : Stock} {i j : Nat} {s : State}
    (h : returnedStock r i j s=some t) :
    ∃ v vh, step longGeometry s.player s.cells[s.player]!.h=some (v,vh) ∧
      scan longGeometry s s.player=[(v,vh,103)] ∧
      t.entities=residual s s.player v cells.length := by
  unfold returnedStock at h
  obtain ⟨vh,hv,h1⟩ := bind_some h
  rcases vh with ⟨v,vh⟩
  dsimp only at h1
  by_cases hscan : (s.cells[s.player]!.h%2 != cutPoses[j]!.2%2 ||
        scan longGeometry s s.player != [(v,vh,103)])=true
  · rw [if_pos hscan] at h1; contradiction
  · rw [if_neg hscan] at h1
    have hscan' : scan longGeometry s s.player=[(v,vh,103)] := by
      simp [Bool.or_eq_true,bne_iff_ne] at hscan
      exact hscan.2
    obtain ⟨eh,_,h3⟩ := bind_some h1
    rcases eh with ⟨e,eh⟩
    dsimp only at h3
    obtain ⟨ah,_,h4⟩ := bind_some h3
    rcases ah with ⟨a,ah⟩
    dsimp only at h4
    have h5 := strip_guard h4
    have h6 := strip_guard h5
    refine ⟨v,vh,hv,hscan',?_⟩
    by_cases hij : i=j
    · subst j
      simp only [beq_self_eq_true,if_true,Option.some.injEq] at h6
      subst t
      rfl
    · simp only [beq_iff_eq,hij,if_false] at h6
      have hh := strip_guard h6
      injection hh with he
      subst t
      rfl

/-- Inverse normalization of a transported compass heading. -/
def unheading (off : Nat→Nat) (q h : Nat) : Nat := (h+4-off q%4)%4

theorem unheading_heading (off : Nat→Nat) (q h : Nat) :
    unheading off q (heading off q h)=h%4 := by
  unfold unheading heading
  omega

def normalize (entry : Nat×Nat×Nat) : Nat×Nat×Nat :=
  (entry.1,entry.2.1,entry.2.2%4)

/-- Extract from the larger board using local indices and inverse headings.
    The two carrier cells are excluded, so only parking stock remains. -/
def globalResidual (f off : Nat→Nat) (t : State) (p v n : Nat) :
    List (Nat×Nat×Nat) :=
  ((List.range n).filter (fun q=>q != p && q != v && t.cells[f q]!.id != 0)).map
    (fun q=>(q,t.cells[f q]!.id,unheading off q t.cells[f q]!.h))

theorem residual_view {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (h : agreeBoard R f off s t) {p v n : Nat}
    (hr : ∀ q, q<n→R q) :
    globalResidual f off t p v n=(residual s p v n).map normalize := by
  unfold globalResidual residual
  rw [List.map_map]
  have hfilter :
      (List.range n).filter (fun q=>q != p && q != v && t.cells[f q]!.id != 0)=
      (List.range n).filter (fun q=>q != p && q != v && s.cells[q]!.id != 0) := by
    apply List.filter_congr
    intro q hq
    have he := (h q (hr q (List.mem_range.mp hq))).2.2
    simp [he,mapEntity]
  rw [hfilter]
  apply List.map_congr_left
  intro q hq
  have hm := List.mem_filter.mp hq
  have he := (h q (hr q (List.mem_range.mp hm.1))).2.2
  have hid : s.cells[q]!.id≠0 := by
    have hh := hm.2
    simp [Bool.and_eq_true,bne_iff_ne] at hh
    exact hh.2
  simp [he,mapEntity,hid,normalize,Function.comp_def,unheading_heading]

theorem inventory_headings :
    inventory.all (fun st=>st.entities.all (fun q=>q.2.2<4))=true := by native_decide

theorem normalize_inventory {st : Stock} (hs : st∈inventory) :
    st.entities.map normalize=st.entities := by
  have h := List.all_eq_true.mp inventory_headings st hs
  have hh : st.entities.map normalize=st.entities.map id := by
    apply List.map_congr_left
    intro q hq
    have hb := List.all_eq_true.mp h q hq
    have hz : q.2.2<4 := of_decide_eq_true hb
    cases q with
    | mk a q => cases q with
      | mk id hd => simp [normalize,Nat.mod_eq_of_lt hz]
  simpa using hh

/-- The certified local inventory is exactly the normalized physical
    inventory visible on the larger map, after a real frame-transferred
    first return. -/
theorem returned_global_stock {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    {before after : Stock} {i j : Nat}
    (hm : related R f off s t) (hr : ∀ q, q<cells.length→R q)
    (hret : returnedStock before i j s=some after) (ha : after∈inventory) :
    ∃ v vh, step longGeometry s.player s.cells[s.player]!.h=some (v,vh) ∧
      scan longGeometry s s.player=[(v,vh,103)] ∧
      globalResidual f off t s.player v cells.length=after.entities := by
  obtain ⟨v,vh,hv,hs,he⟩ := return_entities hret
  have hview := residual_view hm.1 (p:=s.player) (v:=v) hr
  rw [← he,normalize_inventory ha] at hview
  exact ⟨v,vh,hv,hs,hview⟩

/-- Match the first-return cut number using actual player cell indices. -/
def cutView (f : Nat→Nat) (cuts : List (Nat×Nat)) (s : State) : Option Nat :=
  cuts.findIdx? (fun (p,_)=>f p==s.player)

theorem findIdx_map_eq {f : Nat→Nat} (hf : ∀ a b, f a=f b→a=b)
    (xs : List (Nat×Nat)) (p : Nat) :
    xs.findIdx? (fun (a,_)=>f a==f p)=xs.findIdx? (fun (a,_)=>a==p) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨a,h⟩
    simp only [List.findIdx?_cons]
    by_cases he : a=p
    · simp [he]
    · have hneq : f a≠f p := fun h=>he (hf _ _ h)
      simp [hneq,he,ih]

theorem cutView_related {R : Nat→Prop} {f off : Nat→Nat} {s t : State}
    (hf : ∀ a b, f a=f b→a=b) (h : related R f off s t) :
    cutView f cutPoses t=cutIndexLong s := by
  unfold cutView cutIndexLong
  rw [h.2.1]
  exact findIdx_map_eq hf _ _

end HyperbolicBugma.StockView

import BandwidthSearch
namespace HyperbolicBugma.BandwidthDP
open HyperbolicBugma.BandwidthWindow HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

theorem take_clip {A : Type} (xs : List A) (w : Nat) :
    xs.take (xs.length-(xs.length-w))=xs.take w := by
  by_cases hw:w≤xs.length
  · rw [show xs.length-(xs.length-w)=w by omega]
  · rw [show xs.length-(xs.length-w)=xs.length by omega,List.take_length,List.take_of_length_le (by omega)]

theorem built_window {N w k : Nat} {adj : Fin N→Fin N→Bool} {e : Entry N}
    (h : BuildEntry adj w k e) : e.state.window.reverse=e.reverseOrder.take w := by
  induction h with
  | init=>simp [initEntry]
  | @step k e f v _ he ih=>
    obtain ⟨_,_,hs,hr⟩:=extendEntry_shape he
    rw [hs,hr]
    unfold appendState
    dsimp only
    have hh:=take_clip (e.state.window++[v]).reverse w
    simp only [List.length_reverse] at hh
    rw [List.reverse_drop,hh,List.reverse_append,ih]
    cases w with
    | zero=>rfl
    | succ w=>
      simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.take_succ_cons,List.take_take]
      rw [Nat.min_eq_left (by omega)]

theorem idxOf_mem_take {A : Type} [BEq A] [LawfulBEq A] {xs : List A} {u : A} {w : Nat}
    (h : u∈xs.take w) : xs.idxOf u<w := by
  induction xs generalizing w with
  | nil=>simp at h
  | cons v xs ih=>
    cases w with
    | zero=>simp at h
    | succ w=>
      by_cases he : v=u
      · simp [List.idxOf_cons,he]
      · have ht:u∈xs.take w:=by
          simp only [List.take_succ_cons,List.mem_cons] at h
          exact h.resolve_left (Ne.symm he)
        have hlt:=ih ht
        have hb:(v==u)=false:=beq_eq_false_iff_ne.mpr he
        simp [List.idxOf_cons,hb]
        omega

theorem built_span {N w k : Nat} {adj : Fin N→Fin N→Bool} {e : Entry N}
    (h : BuildEntry adj w k e) :
    ∀ u v,u∈e.reverseOrder→v∈e.reverseOrder→adj u v=true→
      e.reverseOrder.idxOf u≤e.reverseOrder.idxOf v+w := by
  induction h with
  | init=>simp [initEntry]
  | @step k e f x hp he ih=>
    obtain ⟨hn,_,hs,hr⟩:=extendEntry_shape he
    have hg:=built_good hp
    intro u v hu hv hadj
    rw [hr] at hu hv ⊢
    by_cases hu' : x=u
    · simp [List.idxOf_cons,hu']
    · have hum:u∈e.reverseOrder:=(List.mem_cons.mp hu).resolve_left (Ne.symm hu')
      by_cases hv' : x=v
      · subst v
        have hwin:u∈e.state.window:=by
          by_cases hwin:u∈e.state.window
          · exact hwin
          · have hplaced := (hg.2.2.2.1 u).mpr hum
            have h := hg.1.2 u x hplaced hwin hadj
            rw [hn] at h
            contradiction
        have htake:u∈e.reverseOrder.take w:=by rw [←built_window hp,List.mem_reverse];exact hwin
        have hlt:=idxOf_mem_take htake
        have hb:(x==u)=false:=beq_eq_false_iff_ne.mpr hu'
        simp [List.idxOf_cons,hb]
        omega
      · have hvm:v∈e.reverseOrder:=(List.mem_cons.mp hv).resolve_left (Ne.symm hv')
        have hspan:=ih u v hum hvm hadj
        simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr hu',beq_eq_false_iff_ne.mpr hv']
        omega

/-- A closed-state run placing every vertex gives a genuine bounded-span
ordering, not just a sequence of locally compatible window signatures. -/
theorem layer_order_sound {N w k : Nat} {adj : Fin N→Fin N→Bool} {nb : Fin N→List (Fin N)}
    {e : Entry N} (he : e∈layers adj nb w k)
    (hfull : ∀ u,e.state.placed u=true) :
    e.reverseOrder.Nodup ∧ e.reverseOrder.length=k ∧
    (∀ u,u∈e.reverseOrder) ∧
    (∀ u v,adj u v=true→e.reverseOrder.idxOf u≤e.reverseOrder.idxOf v+w) := by
  have h:=layers_sound he
  have H:=built_good h
  have hall : ∀ u,u∈e.reverseOrder:=fun u=>(H.2.2.2.1 u).mp (hfull u)
  exact ⟨H.2.2.2.2,H.2.2.1,hall,fun u v hv=>built_span h u v (hall u) (hall v) hv⟩

end HyperbolicBugma.BandwidthDP

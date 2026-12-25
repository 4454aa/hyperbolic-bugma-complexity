import BandwidthOrder
namespace HyperbolicBugma.BandwidthDP
open HyperbolicBugma.BandwidthWindow HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

def admissible {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (xs : List (Fin N)) : Prop :=
  xs.Nodup ∧ ∀ u∈xs,∀ v,adj u v=true→
    (v∈xs→xs.idxOf u≤xs.idxOf v+w) ∧ (v∉xs→xs.idxOf u<w)

theorem admissible_tail {N w : Nat} {adj : Fin N→Fin N→Bool} {x : Fin N} {xs : List (Fin N)}
    (h : admissible adj w (x::xs)) : admissible adj w xs := by
  have hn:=List.nodup_cons.mp h.1
  refine ⟨hn.2,?_⟩
  intro u hu v hadj
  have hxu:x≠u:=fun he=>hn.1 (he ▸ hu)
  have hu':(x==u)=false:=beq_eq_false_iff_ne.mpr hxu
  have H:=h.2 u (by simp [hu]) v hadj
  constructor
  · intro hv
    have hxv:x≠v:=fun he=>hn.1 (he ▸ hv)
    have hv':(x==v)=false:=beq_eq_false_iff_ne.mpr hxv
    have hh:=H.1 (by simp [hv])
    simp [List.idxOf_cons,hu',hv'] at hh
    omega
  · intro hv
    by_cases he:x=v
    · subst v
      have hh:=H.1 (by simp)
      simp [List.idxOf_cons,hu'] at hh
      omega
    · have hm:v∉x::xs:=by simp [hv,Ne.symm he]
      have hh:=H.2 hm
      simp [List.idxOf_cons,hu'] at hh
      omega

theorem idxOf_lt_take_mem {A : Type} [BEq A] [LawfulBEq A] {xs : List A} {u : A} {w : Nat}
    (hu:u∈xs) (h:xs.idxOf u<w) : u∈xs.take w := by
  induction xs generalizing w with
  | nil=>contradiction
  | cons x xs ih=>
    cases w with
    | zero=>omega
    | succ w=>
      by_cases he:x=u
      · simp [he]
      · have hm: u∈xs:=(List.mem_cons.mp hu).resolve_left (Ne.symm he)
        have hb:(x==u)=false:=beq_eq_false_iff_ne.mpr he
        simp [List.idxOf_cons,hb] at h
        have ht:=ih (w:=w) hm h
        simp [ht]

theorem appendWindow_rev {N w : Nat} {s : WindowState (Fin N)} {xs : List (Fin N)} {v : Fin N}
    (h:s.window.reverse=xs.take w) :
    (appendState w s v).window.reverse=(v::xs).take w := by
  unfold appendState
  dsimp only
  have hh:=take_clip (s.window++[v]).reverse w
  simp only [List.length_reverse] at hh
  rw [List.reverse_drop,hh,List.reverse_append,h]
  cases w with
  | zero=>rfl
  | succ w=>
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.take_succ_cons,List.take_take]
    rw [Nat.min_eq_left (by omega)]

theorem build_of_admissible {N w : Nat} {adj : Fin N→Fin N→Bool} {xs : List (Fin N)}
    (h : admissible adj w xs) : ∃ e,BuildEntry adj w xs.length e ∧ e.reverseOrder=xs := by
  induction xs with
  | nil=>exact ⟨initEntry N,BuildEntry.init,rfl⟩
  | cons x xs ih=>
    obtain ⟨a,ha,hr⟩:=ih (admissible_tail h)
    have hg:=built_good ha
    let s:=appendState w a.state x
    have haW:=built_window ha
    rw [hr] at haW
    have hwindow:s.window.reverse=(x::xs).take w:=appendWindow_rev haW
    have hplaced : ∀ u,s.placed u=true↔u∈x::xs:=by
      intro u
      simp [s,appendState,hg.2.2.2.1,hr,Bool.or_eq_true,List.mem_cons,beq_iff_eq,or_comm]
    have hc : stateClosed (fun u v=>adj u v=true) s:=by
      refine ⟨?_,?_⟩
      · intro u hu
        apply (hplaced u).mpr
        have hm:u∈(x::xs).take w:=by rw [←hwindow,List.mem_reverse];exact hu
        exact (List.take_sublist w (x::xs)).subset hm
      · intro u v hu hnot he
        cases hv:s.placed v with
        | true=>rfl
        | false=>
          have huv:u∈x::xs:=(hplaced u).mp hu
          have hnv:v∉x::xs:=fun hm=>by have H:=(hplaced v).mpr hm;rw [hv] at H;contradiction
          have hlt: (x::xs).idxOf u<w:=(h.2 u huv v he).2 hnv
          have hm:=idxOf_lt_take_mem huv hlt
          rw [←hwindow,List.mem_reverse] at hm
          exact False.elim (hnot hm)
    have hn : a.state.placed x=false:=by
      cases he:a.state.placed x with
      | false=>rfl
      | true=>
        have hx: x∈a.reverseOrder:=(hg.2.2.2.1 x).mp he
        rw [hr] at hx
        exact False.elim ((List.nodup_cons.mp h.1).1 hx)
    let b : Entry N:=⟨s,x::a.reverseOrder⟩
    have hb : extendEntry adj w a x=some b:=by
      unfold extendEntry
      simp [hn,closedB_spec.mpr hc,s,b]
    exact ⟨b,BuildEntry.step ha hb,by simp [b,hr]⟩

/-- If a connected structural graph has a width-w order, the executable
signature-pruned search finds an actual width-w order covering all
vertices. Its candidate table size is bounded by codeUniverse_length. -/
theorem recover_order {N w : Nat} (hw : 0<w)
    {adj : Fin N→Fin N→Bool} {nb : Fin N→List (Fin N)}
    (sym : ∀ {u v},adj u v=true→adj v u=true)
    (hnb : ∀ u v,adj u v=true→v∈nb u)
    (conn : ∀ u v,Reach (fun a b=>adj a b=true) u v)
    (hd : ∀ v,(nb v).length≤2*w)
    {xs : List (Fin N)} (hnd : xs.Nodup) (hall : ∀ v,v∈xs)
    (hspan : ∀ u v,adj u v=true→xs.idxOf u≤xs.idxOf v+w) :
    ∃ e∈layers adj nb w xs.length,e.reverseOrder.Nodup ∧
      (∀ v,v∈e.reverseOrder) ∧
      (∀ u v,adj u v=true→e.reverseOrder.idxOf u≤e.reverseOrder.idxOf v+w) := by
  have H:admissible adj w xs:=⟨hnd,fun u _ v he=>⟨fun _=>hspan u v he,fun h=>False.elim (h (hall v))⟩⟩
  obtain ⟨a,ha,hr⟩:=build_of_admissible H
  obtain ⟨e,he,hs⟩:=layers_complete hw sym hnb conn hd ha
  have hfull : ∀ u,e.state.placed u=true:=by
    intro u
    rw [hs]
    exact ((built_good ha).2.2.2.1 u).mpr (by rw [hr];exact hall u)
  have H:=layer_order_sound he hfull
  exact ⟨e,he,H.1,H.2.2.1,H.2.2.2⟩
end HyperbolicBugma.BandwidthDP

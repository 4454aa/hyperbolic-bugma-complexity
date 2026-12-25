import BandwidthDP
namespace HyperbolicBugma.BandwidthDP
open HyperbolicBugma.BandwidthWindow HyperbolicBugma.RouteContraction
set_option maxHeartbeats 1000000

structure Entry (N : Nat) where
  state : WindowState (Fin N)
  reverseOrder : List (Fin N)

def initEntry (N : Nat) : Entry N :=
  ⟨⟨[],fun _=>false⟩,[]⟩

def appendState {N : Nat} (w : Nat) (s : WindowState (Fin N)) (v : Fin N) :
    WindowState (Fin N) :=
  let xs:=s.window++[v]
  ⟨xs.drop (xs.length-w),fun u=>s.placed u || u==v⟩

def closedB {N : Nat} (adj : Fin N→Fin N→Bool) (s : WindowState (Fin N)) : Bool :=
  s.window.all s.placed &&
  (List.finRange N).all (fun u=> !s.placed u || s.window.contains u ||
    (List.finRange N).all (fun v=>!adj u v || s.placed v))

theorem closedB_spec {N : Nat} {adj : Fin N→Fin N→Bool} {s : WindowState (Fin N)} :
    closedB adj s=true ↔ stateClosed (fun u v=>adj u v=true) s := by
  unfold closedB stateClosed Closed
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun u hu=>List.all_eq_true.mp h₁ u hu,?_⟩
    intro u v hp hn ha
    have h:=List.all_eq_true.mp h₂ u (finRange_mem u)
    have hc : s.window.contains u=false:=by
      cases h' : s.window.contains u with
      | false=>rfl
      | true=>exact False.elim (hn (List.contains_iff_mem.mp h'))
    simp only [hp,Bool.not_true,hc,Bool.false_or] at h
    have H:=List.all_eq_true.mp h v (finRange_mem v)
    simpa [ha] using H
  · intro h
    refine ⟨List.all_eq_true.mpr h.1,List.all_eq_true.mpr ?_⟩
    intro u _
    cases hp : s.placed u
    · simp [hp]
    · by_cases hu:u∈s.window
      · simp [hp,hu]
      · have hc : s.window.contains u=false:=by
          cases h' : s.window.contains u with
          | false=>rfl
          | true=>exact False.elim (hu (List.contains_iff_mem.mp h'))
        simp only [hp,Bool.not_true,hc,Bool.false_or]
        apply List.all_eq_true.mpr
        intro v _
        cases hv : adj u v
        · simp [hv]
        · simpa [hv] using h.2 u v hp hu hv

def extendEntry {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat)
    (e : Entry N) (v : Fin N) : Option (Entry N) :=
  let s:=appendState w e.state v
  if !e.state.placed v && closedB adj s then some ⟨s,v::e.reverseOrder⟩ else none

theorem extendEntry_shape {N w : Nat} {adj : Fin N→Fin N→Bool} {e e' : Entry N} {v : Fin N}
    (h : extendEntry adj w e v=some e') :
    e.state.placed v=false ∧ closedB adj e'.state=true ∧
    e'.state=appendState w e.state v ∧ e'.reverseOrder=v::e.reverseOrder := by
  unfold extendEntry at h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
    have he:=Option.some.inj h
    subst e'
    exact ⟨hc.1,hc.2,rfl,rfl⟩
  · contradiction

theorem appendState_bound {N : Nat} (w : Nat) (s : WindowState (Fin N)) (v : Fin N) :
    (appendState w s v).window.length≤w := by
  simp [appendState,List.length_drop];omega

theorem appendState_nonempty {N : Nat} {w : Nat} (hw : 0<w) (s : WindowState (Fin N)) (v : Fin N) :
    (appendState w s v).window≠[] := by
  intro h
  have hl:=congrArg List.length h
  simp [appendState,List.length_drop] at hl
  omega

inductive BuildEntry {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) : Nat→Entry N→Prop where
  | init : BuildEntry adj w 0 (initEntry N)
  | step {k : Nat} {e f : Entry N} {v : Fin N} :
      BuildEntry adj w k e→extendEntry adj w e v=some f→BuildEntry adj w (k+1) f

theorem built_good {N w k : Nat} {adj : Fin N→Fin N→Bool} {e : Entry N}
    (h : BuildEntry adj w k e) :
    stateClosed (fun u v=>adj u v=true) e.state ∧ e.state.window.length≤w ∧
      e.reverseOrder.length=k ∧ (∀ v,e.state.placed v=true↔v∈e.reverseOrder) ∧ e.reverseOrder.Nodup := by
  induction h with
  | init=>simp [initEntry,stateClosed,Closed]
  | @step k e f v hstep he ih=>
    obtain ⟨hn,hc,hs,hr⟩:=extendEntry_shape he
    refine ⟨closedB_spec.mp hc,by rw [hs];exact appendState_bound _ _ _,?_,?_,?_⟩
    · rw [hr,List.length_cons,ih.2.2.1]
    · intro u
      rw [hs,hr]
      simp [appendState,Bool.or_eq_true,ih.2.2.2.1,List.mem_cons,beq_iff_eq,or_comm]
    · rw [hr,List.nodup_cons]
      refine ⟨fun hm=>?_,ih.2.2.2.2⟩
      rw [←ih.2.2.2.1] at hm
      rw [hn] at hm
      contradiction

def candidates {N : Nat} (adj : Fin N→Fin N→Bool) (w : Nat) (es : List (Entry N)) :
    List (Entry N) :=
  es.flatMap (fun e=>(List.finRange N).filterMap (extendEntry adj w e))

def chooseStates {N : Nat} (nb : Fin N→List (Fin N)) (w : Nat) (es : List (Entry N)) :
    List (Entry N) :=
  (codeUniverse N w).filterMap (fun c=>es.find? (fun e=>code nb w e.state==c))

theorem find_code_complete {A K : Type} [BEq K] [LawfulBEq K]
    (f : A→K) {xs : List A} {x : A} (hx : x∈xs) :
    ∃ y,xs.find? (fun z=>f z==f x)=some y ∧ f y=f x := by
  induction xs with
  | nil=>contradiction
  | cons a xs ih=>
    by_cases he : f a=f x
    · exact ⟨a,by simp [List.find?,he],he⟩
    · have hm : x∈xs := by rcases List.mem_cons.mp hx with h|h;subst a;contradiction;exact h
      obtain ⟨y,hy,h⟩:=ih hm
      have he' : (f a==f x)=false:=beq_eq_false_iff_ne.mpr he
      exact ⟨y,by simp [List.find?,he',hy],h⟩

theorem choose_sound {N w : Nat} {nb : Fin N→List (Fin N)} {es : List (Entry N)} {e : Entry N}
    (h : e∈chooseStates nb w es) : e∈es := by
  obtain ⟨c,_,hc⟩:=List.mem_filterMap.mp h
  exact List.mem_of_find?_eq_some hc

theorem choose_complete {N w : Nat} {nb : Fin N→List (Fin N)} {es : List (Entry N)} {e : Entry N}
    (he : e∈es) (hc : code nb w e.state∈codeUniverse N w) :
    ∃ e',e'∈chooseStates nb w es ∧ code nb w e'.state=code nb w e.state := by
  obtain ⟨f,hf,h⟩:=find_code_complete (fun e : Entry N=>code nb w e.state) he
  exact ⟨f,List.mem_filterMap.mpr ⟨_,hc,hf⟩,h⟩

theorem choose_count {N w : Nat} (nb : Fin N→List (Fin N)) (es : List (Entry N)) :
    (chooseStates nb w es).length≤(N+1)^w*2^(2*w*w) := by
  unfold chooseStates
  rw [←codeUniverse_length]
  exact List.length_filterMap_le _ _

def layers {N : Nat} (adj : Fin N→Fin N→Bool) (nb : Fin N→List (Fin N)) (w : Nat) :
    Nat→List (Entry N)
  | 0=>[initEntry N]
  | k+1=>chooseStates nb w (candidates adj w (layers adj nb w k))

theorem layers_sound {N w k : Nat} {adj : Fin N→Fin N→Bool} {nb : Fin N→List (Fin N)}
    {e : Entry N} (h : e∈layers adj nb w k) : BuildEntry adj w k e := by
  induction k generalizing e with
  | zero=>simp [layers] at h;subst e;exact BuildEntry.init
  | succ k ih=>
    have he:=choose_sound (show e∈chooseStates nb w (candidates adj w (layers adj nb w k)) from h)
    obtain ⟨f,hf,hm⟩:=List.mem_flatMap.mp he
    obtain ⟨v,_,hv⟩:=List.mem_filterMap.mp hm
    exact BuildEntry.step (ih hf) hv

theorem layers_complete {N w k : Nat} (hw : 0<w) {adj : Fin N→Fin N→Bool}
    {nb : Fin N→List (Fin N)} (sym : ∀ {u v},adj u v=true→adj v u=true)
    (hnb : ∀ u v,adj u v=true→v∈nb u) (conn : ∀ u v,Reach (fun a b=>adj a b=true) u v)
    (hd : ∀ v,(nb v).length≤2*w)
    {e : Entry N} (h : BuildEntry adj w k e) :
    ∃ f,f∈layers adj nb w k ∧ f.state=e.state := by
  induction h with
  | init=>exact ⟨initEntry N,by simp [layers],rfl⟩
  | @step k e f v he hf ih=>
    obtain ⟨a,ha,hs⟩:=ih
    let b : Entry N:=⟨appendState w a.state v,v::a.reverseOrder⟩
    have hb : extendEntry adj w a v=some b:=by
      obtain ⟨hnot,hclosed,hstate,_⟩:=extendEntry_shape hf
      unfold extendEntry
      simp only [hs,hnot,Bool.not_false,Bool.true_and,←hstate,hclosed,if_true]
      simp only [b,hs,←hstate]
    have hmem : b∈candidates adj w (layers adj nb w k) :=
      List.mem_flatMap.mpr ⟨a,ha,List.mem_filterMap.mpr ⟨v,finRange_mem v,hb⟩⟩
    have hvalid : BuildEntry adj w (k+1) b:=BuildEntry.step (layers_sound ha) hb
    have hg:=built_good hvalid
    obtain ⟨c,hc,hcode⟩:=choose_complete hmem (code_mem hg.2.1 hd)
    have hcgood := built_good (layers_sound (show c∈layers adj nb w (k+1) from hc))
    have hne : b.state.window≠[]:=appendState_nonempty hw _ _
    have hce : b.state=c.state:=code_injective_on_closed sym hnb conn hg.1 hcgood.1 hne hcode.symm
    have hbfs : b.state=f.state:=by
      have hshape: f.state=appendState w e.state v:=(extendEntry_shape hf).2.2.1
      simp [b,hs,hshape]
    exact ⟨c,hc,hce.symm.trans hbfs⟩

end HyperbolicBugma.BandwidthDP

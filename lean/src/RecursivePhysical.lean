import MacroTransport
import WeightedFirst
namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

inductive Stock : Nat→Type where
  | nil : Stock 0
  | layer {n : Nat} (u v : Lock) (tail : Stock n) : Stock (n+1)
  deriving DecidableEq,Repr

structure State (n : Nat) where
  port : Nat   -- 8*layer + local regular cut
  stock : Stock n
  deriving DecidableEq,Repr

def startStock : (n : Nat)→Stock n
  | 0=>.nil
  | n+1=>.layer MacroTransport.q10 MacroTransport.q01 (startStock n)

def endStock : (n : Nat)→Stock n
  | 0=>.nil
  | n+1=>.layer MacroTransport.q01 MacroTransport.q10 (startStock n)

def left (n : Nat) : State n := ⟨1,startStock n⟩
def right (n : Nat) : State n := ⟨5,endStock n⟩

def childLift {n : Nat} (u v : Lock) (s : State n) : State (n+1) :=
  ⟨8+s.port,.layer u v s.stock⟩

/-- The macro port numbers 8 and 9 identify the two actual exterior cuts
of the child; all eight parent ports retain their original numbering. -/
def portCode (p : Nat) := if p==8 then 9 else if p==9 then 13 else p

def macroState (n : Nat) (x : MacroTransport.Node) : State (n+1) :=
  ⟨portCode x.p,.layer x.u x.v (if x.right then endStock n else startStock n)⟩

def isCut {n : Nat} (s : State n) : Prop := s.port<8 ∨ s.port=9 ∨ s.port=13

inductive Edge : {n : Nat}→State n→State n→Nat→Prop where
  | wire {n : Nat} {p q c : Nat} (u v : Lock) (stock : Stock n)
      (h : (p,q,c)∈MacroTransport.wires (n==0)) :
      Edge (⟨portCode p,.layer u v stock⟩ : State (n+1)) ⟨portCode q,.layer u v stock⟩ c
  | lock {n : Nat} {p : Nat} {u v : Lock} {b : MacroTransport.Node} {c : Nat} (stock : Stock n)
      (h : MacroTransport.parentCross ⟨p,u,v,false⟩=some (b,c)) :
      Edge (⟨p,.layer u v stock⟩ : State (n+1)) ⟨b.p,.layer b.u b.v stock⟩ c
  | child {n : Nat} {s t : State n} {c : Nat} (u v : Lock)
      (h : Edge s t c) : Edge (childLift u v s) (childLift u v t) c

def wireOK (p : Nat) : Prop := p<10 ∧ p≠1 ∧ p≠5

theorem wire_ports {base : Bool} {p q c : Nat} (h : (p,q,c)∈MacroTransport.wires base) :
    wireOK p ∧ wireOK q := by
  cases base <;> simp [MacroTransport.wires,MacroTransport.sym] at h <;> rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp_all [wireOK]

theorem portCode_lt8 {p : Nat} (h : p<8) : portCode p=p := by
  simp [portCode,show p≠8 from by omega,show p≠9 from by omega]

theorem portCode_cut {p : Nat} (h : p<10) : portCode p<8 ∨ portCode p=9 ∨ portCode p=13 := by
  by_cases h8 : p=8
  · simp [portCode,h8]
  · by_cases h9 : p=9
    · simp [portCode,h9,h8]
    · simp [portCode,h8,h9]; omega

theorem portCode_inj {p q : Nat} (hp : p<10) (hq : q<10) (h : portCode p=portCode q) : p=q := by
  unfold portCode at h
  by_cases h8 : p=8 <;> by_cases h9 : p=9 <;>
  by_cases k8 : q=8 <;> by_cases k9 : q=9 <;> simp_all <;> omega

theorem code_eq_local {p q : Nat} (hp : p<10) (hq : q<8) (h : portCode p=q) : p=q := by
  apply portCode_inj hp (by omega)
  rw [portCode_lt8 hq]
  exact h

theorem parentCross_ports {p : Nat} {u v : Lock} {r : Bool} {b : MacroTransport.Node} {c : Nat}
    (h : MacroTransport.parentCross ⟨p,u,v,r⟩=some (b,c)) : p<8 ∧ b.p<8 ∧ b.right=r := by
  by_cases hp : p≥8
  · simp [MacroTransport.parentCross,hp] at h
  · cases hx : (if p<4 then u else v).cross (MacroTransport.decodePort (p%4)) with
    | none => simp [MacroTransport.parentCross,hp,hx,bind,Option.bind] at h
    | some z =>
      rcases z with ⟨p',q⟩
      simp [MacroTransport.parentCross,hp,hx,bind,Option.bind,Pure.pure] at h
      by_cases hl : p<4
      · simp [hl] at h
        obtain ⟨hb,_⟩ := h
        subst b
        cases p' <;> simp [MacroTransport.encodePort] <;> omega
      · simp [hl] at h
        obtain ⟨hb,_⟩ := h
        subst b
        cases p' <;> simp [MacroTransport.encodePort] <;> omega

theorem parentCross_side {p : Nat} {u v : Lock} {b : MacroTransport.Node} {c : Nat}
    (h : MacroTransport.parentCross ⟨p,u,v,false⟩=some (b,c)) (r : Bool) :
    MacroTransport.parentCross ⟨p,u,v,r⟩=some ({b with right:=r},c) := by
  by_cases hp : p≥8
  · simp [MacroTransport.parentCross,hp] at h
  · cases hx : (if p<4 then u else v).cross (MacroTransport.decodePort (p%4)) with
    | none => simp [MacroTransport.parentCross,hp,hx,bind,Option.bind] at h
    | some z =>
      rcases z with ⟨p',q⟩
      simp [MacroTransport.parentCross,hp,hx,bind,Option.bind,Pure.pure] at h ⊢
      by_cases hl : p<4 <;> simp [hl] at h ⊢
      all_goals obtain ⟨hb,hc⟩ := h; subst b; simp [hc]

theorem parentCross_update_side {p : Nat} {u v : Lock} {b : MacroTransport.Node} {c : Nat} {oldr : Bool}
    (h : MacroTransport.parentCross ⟨p,u,v,oldr⟩=some (b,c)) (r : Bool) :
    MacroTransport.parentCross ⟨p,u,v,r⟩=some ({b with right:=r},c) := by
  by_cases hp : p≥8
  · simp [MacroTransport.parentCross,hp] at h
  · cases hx : (if p<4 then u else v).cross (MacroTransport.decodePort (p%4)) with
    | none => simp [MacroTransport.parentCross,hp,hx,bind,Option.bind] at h
    | some z =>
      rcases z with ⟨p',q⟩
      simp [MacroTransport.parentCross,hp,hx,bind,Option.bind,Pure.pure] at h ⊢
      by_cases hl : p<4 <;> simp [hl] at h ⊢
      all_goals obtain ⟨hb,hc⟩ := h; subst b; simp [hc]


theorem no_edge_zero {a b : State 0} {c : Nat} (h : Edge a b c) : False := by cases h

theorem no_wrong_left {n : Nat} {a b : State (n+1)} {c : Nat} (ha : a.port=1) (hs : a.stock=endStock (n+1)) :
    ¬Edge a b c := by
  intro h
  cases h with
  | wire u v stock he =>
    have hp := (wire_ports he).1
    unfold wireOK at hp
    have hh : portCode _ = 1 := ha
    have heq := code_eq_local hp.1 (by decide : 1<8) hh
    exact hp.2.1 heq
  | lock stock he =>
    simp [endStock] at hs
    obtain ⟨hu,hv,_⟩ := hs
    simp only [State.port] at ha
    simp [ha,hu,hv,MacroTransport.parentCross,MacroTransport.q01,MacroTransport.q10,MacroTransport.decodePort,Lock.cross,bind,Option.bind] at he
  | child u v h => simp [childLift] at ha; omega

theorem no_wrong_right {n : Nat} {a b : State (n+1)} {c : Nat} (ha : a.port=5) (hs : a.stock=startStock (n+1)) :
    ¬Edge a b c := by
  intro h
  cases h with
  | wire u v stock he =>
    have hp := (wire_ports he).1
    unfold wireOK at hp
    have hh : portCode _ = 5 := ha
    have heq := code_eq_local hp.1 (by decide : 5<8) hh
    exact hp.2.2 heq
  | lock stock he =>
    simp [startStock] at hs
    obtain ⟨hu,hv,_⟩ := hs
    simp only [State.port] at ha
    simp [ha,hu,hv,MacroTransport.parentCross,MacroTransport.q01,MacroTransport.q10,MacroTransport.decodePort,Lock.cross,bind,Option.bind] at he
  | child u v h => simp [childLift] at ha; omega

theorem macro_start (n : Nat) : macroState n MacroTransport.start=left (n+1) := rfl
theorem macro_finish (n : Nat) : macroState n MacroTransport.finish=right (n+1) := rfl

theorem macro_cut {n : Nat} {a : MacroTransport.Node} (h : a.p<10) : isCut (macroState n a) :=
  portCode_cut h


inductive ParentEdge (n : Nat) : State (n+1)→State (n+1)→Nat→Prop where
  | wire {p q c : Nat} (u v : Lock) (stock : Stock n)
      (h : (p,q,c)∈MacroTransport.wires (n==0)) :
      ParentEdge n ⟨portCode p,.layer u v stock⟩ ⟨portCode q,.layer u v stock⟩ c
  | lock {p : Nat} {u v : Lock} {b : MacroTransport.Node} {c : Nat} (stock : Stock n)
      (h : MacroTransport.parentCross ⟨p,u,v,false⟩=some (b,c)) :
      ParentEdge n ⟨p,.layer u v stock⟩ ⟨b.p,.layer b.u b.v stock⟩ c

theorem parent_to_edge {n : Nat} {s t : State (n+1)} {k : Nat} (h : ParentEdge n s t k) : Edge s t k := by
  cases h with
  | wire u v stock h => exact Edge.wire u v stock h
  | lock stock h => exact Edge.lock stock h

theorem parent_cuts {n : Nat} {s t : State (n+1)} {k : Nat} (h : ParentEdge n s t k) :
    isCut s ∧ isCut t := by
  cases h with
  | wire u v stock h =>
    obtain ⟨hp,hq⟩ := wire_ports h
    exact ⟨portCode_cut hp.1,portCode_cut hq.1⟩
  | lock stock h =>
    obtain ⟨hp,hq,_⟩ := parentCross_ports h
    exact ⟨Or.inl hp,Or.inl hq⟩

theorem edge_view {n : Nat} {s t : State (n+1)} {k : Nat} (h : Edge s t k) :
    ParentEdge n s t k ∨ ∃ u v x y, s=childLift u v x ∧ t=childLift u v y ∧ Edge x y k := by
  cases h with
  | wire u v stock h => exact Or.inl (ParentEdge.wire u v stock h)
  | lock stock h => exact Or.inl (ParentEdge.lock stock h)
  | child u v h => exact Or.inr ⟨u,v,_,_,rfl,rfl,h⟩

theorem childLift_inj {n : Nat} {u v u' v' : Lock} {x y : State n}
    (h : childLift u v x=childLift u' v' y) : u=u' ∧ v=v' ∧ x=y := by
  rcases x with ⟨p,s⟩
  rcases y with ⟨q,t⟩
  simp [childLift] at h
  obtain ⟨hp,hu,hv,hs⟩ := h
  exact ⟨hu,hv,by subst q; subst t; rfl⟩

theorem child_end {n : Nat} {u v : Lock} {x : State n}
    (h : isCut (childLift u v x)) : x.port=1 ∨ x.port=5 := by
  simp only [isCut,childLift] at h
  omega

theorem first_view {n : Nat} {s t : State (n+1)} {k : Nat}
    (h : WFirst (@Edge (n+1)) isCut s t k) :
    ParentEdge n s t k ∨ ∃ u v x y,
      s=childLift u v x ∧ t=childLift u v y ∧
      WPath (@Edge n) x y k ∧ (y.port=1 ∨ y.port=5) := by
  induction h with
  | hit h he =>
    rcases edge_view h with hp|⟨u,v,x,y,rfl,rfl,hxy⟩
    · exact Or.inl hp
    · exact Or.inr ⟨u,v,x,y,rfl,rfl,by simpa using WPath.cons hxy (WPath.nil _),child_end he⟩
  | extend h hn _ ih =>
    rcases edge_view h with hp|⟨u,v,x,y,rfl,rfl,hxy⟩
    · exact False.elim (hn (parent_cuts hp).2)
    · rcases ih with hp|⟨u',v',y',z,hy,hz,hw,hend⟩
      · exact False.elim (hn (parent_cuts hp).1)
      · obtain ⟨rfl,rfl,rfl⟩ := childLift_inj hy
        exact Or.inr ⟨u,v,x,z,rfl,hz,WPath.cons hxy hw,hend⟩

theorem child_path_lift {n : Nat} {x y : State n} {k : Nat} (u v : Lock) (w : WPath (@Edge n) x y k) :
    WPath (@Edge (n+1)) (childLift u v x) (childLift u v y) k := by
  induction w with
  | nil => exact WPath.nil _
  | cons h _ ih => exact WPath.cons (Edge.child u v h) ih


theorem parent_project {n : Nat} {s t : State (n+1)} {k c : Nat} {a : MacroTransport.Node}
    (ha : a.p<10) (hs : s=macroState n a) (h : ParentEdge n s t k) :
    ∃ b, t=macroState n b ∧ MacroTransport.edge (n==0) c a b k := by
  cases h with
  | @wire p q k u v stock he =>
    have hp := (wire_ports he).1.1
    have hsport := congrArg State.port hs
    have hh : p=a.p := portCode_inj hp ha hsport
    have hstock := congrArg State.stock hs
    simp [macroState] at hstock
    obtain ⟨rfl,rfl,rfl⟩ := hstock
    let b : MacroTransport.Node := {a with p:=q}
    refine ⟨b,rfl,⟨⟨b,k,0⟩,?_,rfl,by simp⟩⟩
    unfold MacroTransport.next
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨(p,q,k),he,by simp [hh,b]⟩
  | @lock p u v b k stock he =>
    have hp := (parentCross_ports he).1
    have hq := (parentCross_ports he).2.1
    have hsport := congrArg State.port hs
    have hh : a.p=p := code_eq_local ha hp hsport.symm
    have hstock := congrArg State.stock hs
    simp [macroState] at hstock
    obtain ⟨rfl,rfl,rfl⟩ := hstock
    let b' : MacroTransport.Node := {b with right:=a.right}
    have hcross : MacroTransport.parentCross a=some (b',k) := by
      have hx := parentCross_side he a.right
      have ha' : (⟨p,a.u,a.v,a.right⟩ : MacroTransport.Node)=a := by
        cases a; simp only at hh; subst p; rfl
      rw [ha'] at hx
      exact hx
    refine ⟨b',?_,⟨⟨b',k,0⟩,?_,rfl,by simp⟩⟩
    · simp [macroState,b',portCode_lt8 hq]
    · unfold MacroTransport.next
      apply List.mem_append_left
      apply List.mem_append_right
      simp [hcross]

end HyperbolicBugma.RecursivePhysical



import ChildInterface
namespace HyperbolicBugma.RecursivePhysical
open HyperbolicBugma HyperbolicBugma.Segments

theorem macro_child_view {n : Nat} {a : MacroTransport.Node} {u v : Lock} {x : State n}
    (ha : a.p<10) (h : macroState n a=childLift u v x) :
    (a.p=8 ∧ x.port=1 ∨ a.p=9 ∧ x.port=5) ∧
    u=a.u ∧ v=a.v ∧ x.stock=endpointStock n a.right := by
  have hp := congrArg State.port h
  have hs := congrArg State.stock h
  simp [macroState,childLift,endpointStock] at hs
  obtain ⟨hu,hv,hx⟩ := hs
  refine ⟨?_,hu.symm,hv.symm,hx.symm⟩
  change portCode a.p=8+x.port at hp
  by_cases h8 : a.p=8
  · simp [portCode,h8] at hp
    exact Or.inl ⟨h8,by omega⟩
  · by_cases h9 : a.p=9
    · simp [portCode,h8,h9] at hp
      exact Or.inr ⟨h9,by omega⟩
    · simp [portCode,h8,h9] at hp
      omega

theorem childLift_macro {n : Nat} {a : MacroTransport.Node} {r : Bool} {y : State n}
    (hy : Endpoint y) (hs : y.stock=endpointStock n r) :
    childLift a.u a.v y=macroState n {a with p:=if y.port==1 then 8 else 9,right:=r} := by
  rcases hy with hy|hy <;> simp [childLift,macroState,portCode,hy,hs,endpointStock]

theorem path_zero_same {x y : State 0} {k : Nat} (w : WPath (@Edge 0) x y k) : x=y := by
  cases w with
  | nil => rfl
  | cons h _ => exact False.elim (no_edge_zero h)

theorem nonzero_of_cross {n : Nat} {x y : State n} {k : Nat}
    (h : x.port≠y.port) (w : WPath (@Edge n) x y k) : n≠0 := by
  intro hn
  subst n
  exact h (congrArg State.port (path_zero_same w))

theorem first_project {n c : Nat} (ci : ChildInterface n c)
    {a : MacroTransport.Node} {s t : State (n+1)} {k : Nat}
    (ha : a.p<10) (hs : s=macroState n a) (h : WFirst (@Edge (n+1)) isCut s t k) :
    ∃ b cost, b.p<10 ∧ t=macroState n b ∧ WPath (MacroTransport.edge (n==0) c) a b cost ∧ cost≤k := by
  rcases first_view h with hp|⟨u,v,x,y,hx,hy,w,hend⟩
  · obtain ⟨b,ht,he⟩ := parent_project ha hs hp
    exact ⟨b,k,(MacroTransport.reverse_edge ha he).1,ht,by simpa using WPath.cons he (WPath.nil _),by omega⟩
  · have hcut := macro_child_view ha (hs.symm.trans hx)
    obtain ⟨hpos,hu,hv,hstock⟩ := hcut
    have hxp : Endpoint x := by rcases hpos with h|h
                                · exact Or.inl h.2
                                · exact Or.inr h.2
    obtain ⟨r',hystock,hpass⟩ := ci x y k a.right hxp hend hstock w
    subst u; subst v
    let b := {a with p:=if y.port==1 then 8 else 9,right:=r'}
    have htb : t=macroState n b := hy.trans (childLift_macro hend hystock)
    rcases hpass with hsame|hf|hb
    · obtain ⟨hxy,hr⟩ := hsame
      have hab : b=a := by
        rcases hpos with hl|hl
        · cases a; simp_all [b] <;> omega
        · cases a; simp_all [b] <;> omega
      exact ⟨a,0,ha,by simpa [hab] using htb,WPath.nil _,by omega⟩
    · obtain ⟨hxl,hyr,hr,hr',hc⟩ := hf
      have hn := nonzero_of_cross (by omega : x.port≠y.port) w
      have hpa : a.p=8 := by rcases hpos with h|h <;> omega
      have hpb : b.p=9 := by simp [b,hyr]
      have he : MacroTransport.edge (n==0) c a b c := by
        refine ⟨⟨b,0,1⟩,?_,rfl,by simp⟩
        unfold MacroTransport.next
        apply List.mem_append_right
        simp [hn,hpa,hr,b,hyr,hr']
      exact ⟨b,c,by omega,htb,by simpa using WPath.cons he (WPath.nil _),hc⟩
    · obtain ⟨hxr,hyl,hr,hr',hc⟩ := hb
      have hn := nonzero_of_cross (by omega : x.port≠y.port) w
      have hpa : a.p=9 := by rcases hpos with h|h <;> omega
      have hpb : b.p=8 := by simp [b,hyl]
      have he : MacroTransport.edge (n==0) c a b c := by
        refine ⟨⟨b,0,1⟩,?_,rfl,by simp⟩
        unfold MacroTransport.next
        apply List.mem_append_right
        simp [hn,hpa,hr,b,hyl,hr']
      exact ⟨b,c,by omega,htb,by simpa using WPath.cons he (WPath.nil _),hc⟩

theorem macro_projection {n c : Nat} (ci : ChildInterface n c)
    {a : MacroTransport.Node} {s t : State (n+1)} {k : Nat}
    (ha : a.p<10) (hs : s=macroState n a) (ht : isCut t)
    (w : WPath (@Edge (n+1)) s t k) :
    ∃ b cost, b.p<10 ∧ t=macroState n b ∧ WPath (MacroTransport.edge (n==0) c) a b cost ∧ cost≤k := by
  have hv := weighted_factor w ht
  exact weighted_project (rel:=fun a s=>s=macroState n a) (good:=fun a=>a.p<10)
    (fun ha hs h=>first_project ci ha hs h) hv ha hs

theorem macro_endpoint {n c : Nat} (ci : ChildInterface n c)
    {s t : State (n+1)} {k : Nat} (hs : s=left (n+1) ∨ s=right (n+1))
    (w : WPath (@Edge (n+1)) s t k) :
    (t.port=1→t=left (n+1)) ∧ (t.port=5→t=right (n+1)) := by
  obtain ⟨a,ha,hstart⟩ : ∃ a : MacroTransport.Node, s=macroState n a ∧
      (a=MacroTransport.start ∨ a=MacroTransport.finish) := by
    rcases hs with rfl|rfl
    · exact ⟨MacroTransport.start,rfl,Or.inl rfl⟩
    · exact ⟨MacroTransport.finish,rfl,Or.inr rfl⟩
  have hp : a.p<10 := by rcases hstart with rfl|rfl <;> decide
  constructor
  · intro h
    obtain ⟨b,c,hb,ht,hw,_⟩ := macro_projection ci hp ha (Or.inl (by omega)) w
    have he : b.p=1 := code_eq_local hb (by decide) ((congrArg State.port ht).symm.trans h)
    rw [(MacroTransport.from_either_unique hstart hw).2.1 he,macro_start] at ht
    exact ht
  · intro h
    obtain ⟨b,c,hb,ht,hw,_⟩ := macro_projection ci hp ha (Or.inl (by omega)) w
    have he : b.p=5 := code_eq_local hb (by decide) ((congrArg State.port ht).symm.trans h)
    rw [(MacroTransport.from_either_unique hstart hw).2.2 he,macro_finish] at ht
    exact ht

end HyperbolicBugma.RecursivePhysical

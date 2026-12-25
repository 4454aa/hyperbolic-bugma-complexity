import LockLift
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma HyperbolicBugma.LockCheck HyperbolicBugma.RecursivePhysical HyperbolicBugma.MacroTransport
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def setLabel (f : Nat→Lock) (i : Nat) (r : Lock) := fun j=>if j=i then r else f j

def labelsFrom : (n : Nat)→(Nat→Lock)→RecursivePhysical.Stock n
  | 0,_=>.nil
  | n+1,get=>.layer (get 0) (get 1) (labelsFrom n (fun i=>get (i+2)))

theorem labelsFrom_seed (n : Nat) (get : Nat→Seed) :
    labelsFrom n (fun i=>seedLock (get i))=stockLabels n get := by
  induction n generalizing get with
  | zero=>rfl
  | succ n ih=>simp [labelsFrom,stockLabels,ih]

theorem labelsFrom_update (n : Nat) (get : Nat→Seed) (i : Nat) (r : Seed) :
    labelsFrom n (setLabel (fun j=>seedLock (get j)) i (seedLock r))=
    stockLabels n (stockUpdate get i r) := by
  rw [←labelsFrom_seed]
  congr 1
  funext j
  by_cases h:j=i <;> simp [setLabel,stockUpdate,h]

def LockView (n : Nat) (f : Nat→Lock) (s t : RecursivePhysical.State n) (k : Nat) : Prop :=
  ∃ l<n,∃ b<2,∃ j<4,∃ j'<4,∃ r : Lock,
    s.port=8*l+4*b+j ∧ (f (2*l+b)).cross (decodePort j)=some (decodePort j',r) ∧
    t=⟨8*l+4*b+j',labelsFrom n (setLabel f (2*l+b) r)⟩ ∧
    k=(if j%2==0 then 94 else 98)

def WireView (n : Nat) (f : Nat→Lock) (s t : RecursivePhysical.State n) (k : Nat) : Prop :=
  ∃ l<n,∃ p q : Nat,
    (p,q,k)∈wires (l+1==n) ∧ s.port=8*l+portCode p ∧
    t=⟨8*l+portCode q,labelsFrom n f⟩

theorem edge_view {n : Nat} {s t : RecursivePhysical.State n} {k : Nat}
    (h : RecursivePhysical.Edge s t k) {f : Nat→Lock} (hf : s.stock=labelsFrom n f) :
    WireView n f s t k ∨ LockView n f s t k := by
  induction h generalizing f with
  | @wire n p q k u v stock h =>
    left
    exact ⟨0,by omega,p,q,by simpa using h,by simp,by simpa using hf⟩
  | @lock n p u v B c stock h =>
    right
    have hp:=parentCross_ports h
    have hh:f (p/4)=if p<4 then u else v:=by
      have h1: u=f 0 ∧ v=f 1 := by
        have h2:u=f 0 ∧ v=f 1 ∧ stock=labelsFrom n (fun i=>f (i+2)):=by simpa [labelsFrom] using hf
        exact ⟨h2.1,h2.2.1⟩
      by_cases h2:p<4
      · simp [h2,show p/4=0 by omega,h1.1]
      · simp [h2,show p/4=1 by omega,h1.2]
    have hstock:stock=labelsFrom n (fun i=>f (i+2)):=by
      have h2:u=f 0 ∧ v=f 1 ∧ stock=labelsFrom n (fun i=>f (i+2)):=by simpa [labelsFrom] using hf
      exact h2.2.2
    let b:=p/4
    let j:=p%4
    have hB:b<2:=by dsimp [b];omega
    have hJ:j<4:=by dsimp [j];omega
    unfold parentCross at h
    simp only [show ¬p≥8 by omega,if_false] at h
    cases hcross: (if p<4 then u else v).cross (decodePort (p%4)) with
    | none=>simp [hcross,bind,Option.bind] at h
    | some ans=>
      obtain ⟨P,r⟩:=ans
      let j':=encodePort P
      have hJ':j'<4:=by cases P <;> decide
      have hdec:decodePort j'=P:=by cases P <;> rfl
      have hc':(f (2*0+b)).cross (decodePort j)=some (decodePort j',r):=by
        simpa [b,j,hh,hdec] using hcross
      refine ⟨0,by omega,b,hB,j,hJ,j',hJ',r,?_,hc',?_,?_⟩
      · dsimp [b,j];omega
      · by_cases h2:p<4
        · simp only [hcross,bind,Option.bind,Pure.pure] at h
          simp [h2] at h
          obtain ⟨hB',hc⟩:=h
          subst B
          have b0:b=0:=by dsimp [b];omega
          simp [b0,j',labelsFrom,setLabel,hstock]
          exact ((show u=f 0 ∧ v=f 1 ∧ stock=labelsFrom n (fun i=>f (i+2)) by simpa [labelsFrom] using hf).2.1)
        · simp only [hcross,bind,Option.bind,Pure.pure] at h
          simp [h2] at h
          obtain ⟨hB',hc⟩:=h
          subst B
          have b1:b=1:=by dsimp [b];omega
          simp [b1,j',labelsFrom,setLabel,hstock]
          exact ((show u=f 0 ∧ v=f 1 ∧ stock=labelsFrom n (fun i=>f (i+2)) by simpa [labelsFrom] using hf).1)
      · simp only [hcross,bind,Option.bind,Pure.pure] at h
        by_cases h2:p<4 <;> simp [h2] at h
        all_goals obtain ⟨_,hc⟩:=h
        all_goals rw [←hc];simp [j,show p%4%2=p%2 by omega]
  | @child n s t c u v h ih=>
    have hfull:u=f 0 ∧ v=f 1 ∧ s.stock=labelsFrom n (fun i=>f (i+2)):=by simpa [childLift,labelsFrom] using hf
    have hstock:=hfull.2.2
    rcases ih hstock with h|h
    · obtain ⟨l,hl,p,q,hw,hp,ht⟩:=h
      left
      refine ⟨l+1,by omega,p,q,?_,?_,?_⟩
      · simpa [show (l+1+1==n+1)=(l+1==n) by simp] using hw
      · simp [childLift,hp];omega
      · subst t
        simp [childLift,labelsFrom]
        have hh:u=f 0 ∧ v=f 1 := ⟨hfull.1,hfull.2.1⟩
        simp [hh.1,hh.2];omega
    · obtain ⟨l,hl,b,hb,j,hj,j',hj',r,hs,hstep,ht,hk⟩:=h
      right
      refine ⟨l+1,by omega,b,hb,j,hj,j',hj',r,?_,?_,?_,hk⟩
      · simp [childLift,hs];omega
      · simpa [show 2*(l+1)+b=2*l+b+2 by omega] using hstep
      · subst t
        have hh:u=f 0 ∧ v=f 1 := ⟨hfull.1,hfull.2.1⟩
        have ht:(fun i=>setLabel f (2*(l+1)+b) r (i+2))=setLabel (fun i=>f (i+2)) (2*l+b) r:=by
          funext i
          simp [setLabel,show i+2=2*(l+1)+b ↔ i=2*l+b by omega]
        simp [childLift,labelsFrom,setLabel,show 0≠2*(l+1)+b by omega,
          show 1≠2*(l+1)+b by omega,hh.1,hh.2]
        constructor
        · omega
        · congr 1
          funext i
          simp [setLabel,show i+2=2*(l+1)+b ↔ i=2*l+b by omega]

end HyperbolicBugma.GlobalTransport

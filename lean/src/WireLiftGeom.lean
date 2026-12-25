import WireLiftShape
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.FastDistances HyperbolicBugma.MacroTransport HyperbolicBugma.RecursivePhysical
set_option maxHeartbeats 1000000

def parentRef (n l p : Nat) : Nat :=
  let u:=8*l+portCode p
  (rootRep n (u/8) (u%8)).layer - portCode p/8

theorem wire_code_shape {n l p q c : Nat} (hl : l<n) (hw : (p,q,c)∈wires (l+1==n)) :
    ((portCode p=2∨portCode p=6) ∧ portCode q<8) ∨
    ((portCode p=0∨portCode p=3∨portCode p=4∨portCode p=7) ∧
      (portCode q<8 ∨ l+1<n ∧ 8≤portCode q ∧ portCode q<16)) ∨
    ((portCode p=9∨portCode p=13) ∧ portCode q<8 ∧ l+1<n) := by
  rcases wire_shape hl hw with h|h|h
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [portCode]
  · obtain ⟨hp,hq⟩:=h
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> simp [portCode]
  · obtain ⟨hl',h⟩:=h
    rcases h with ⟨hp,rfl⟩|⟨hp,rfl⟩|⟨rfl,hp⟩|⟨rfl,hp⟩ <;> rcases hp with rfl|rfl <;> simp [portCode,hl']

theorem ref_parent_geometry {n l p q c : Nat} (hn : 3≤n) (hl : l<n)
    (hw : (p,q,c)∈wires (l+1==n)) :
    let u:=8*l+portCode p
    let rep:=rootRep n (u/8) (u%8)
    let b:=parentRef n l p
    b<4 ∧ rep.kind.allowedLayer b ∧
    rep.kind.allowedLayer (b+portCode q/8) ∧
    rep.kind.layerImage n b=l ∧
    rep.layer=b+portCode p/8 := by
  have hs:=wire_code_shape hl hw
  dsimp only
  unfold parentRef
  generalize hP : portCode p=P at hs ⊢
  generalize hQ : portCode q=Q at hs ⊢
  clear hw hP hQ
  rcases hs with ⟨hp,hq⟩|⟨hp,hq⟩|⟨hp,hq,hl'⟩
  · have hp8:P<8:=by omega
    simp only [show (8*l+P)/8=l by omega,show (8*l+P)%8=P by omega,
      show P/8=0 by omega,show Q/8=0 by omega]
    simp only [Nat.sub_zero,Nat.add_zero]
    unfold rootRep
    by_cases h0:l=0
    · simp [h0,WindowKind.allowedLayer,WindowKind.layerImage]
    · by_cases h1:l+1=n
      · simp [h0,h1,WindowKind.allowedLayer,WindowKind.layerImage] <;> omega
      · simp [h0,h1,hp,WindowKind.allowedLayer,WindowKind.layerImage] <;> omega
  · have hp8:P<8:=by omega
    have hp26:¬(P=2∨P=6):=by omega
    have hp15:¬(P=1∨P=5):=by omega
    simp only [show (8*l+P)/8=l by omega,show (8*l+P)%8=P by omega,show P/8=0 by omega]
    simp only [Nat.sub_zero,Nat.add_zero]
    unfold rootRep
    by_cases h0:l=0
    · simp [h0,WindowKind.allowedLayer,WindowKind.layerImage]
      omega
    · by_cases h1:l+1=n
      · have hq8:Q<8:=by omega
        simp [h0,h1,show Q/8=0 by omega,WindowKind.allowedLayer,WindowKind.layerImage]
        omega
      · by_cases h2:l+2=n
        · simp [h0,h1,hp26,hp15,h2,WindowKind.allowedLayer,WindowKind.layerImage]
          omega
        · simp [h0,h1,hp26,hp15,h2,WindowKind.allowedLayer,WindowKind.layerImage]
          omega
  · have hp8:P/8=1:=by omega
    have hpmod:P%8=1∨P%8=5:=by omega
    have hq8:Q/8=0:=by omega
    simp only [show (8*l+P)/8=l+1 by omega,show (8*l+P)%8=P%8 by omega,hp8,hq8]
    simp only [Nat.add_zero]
    unfold rootRep
    have hp26:¬(P%8=2∨P%8=6):=by omega
    by_cases h1:l+1+1=n
    · simp [h1,WindowKind.allowedLayer,WindowKind.layerImage];omega
    · by_cases h0:l=0
      · simp [h0,h1,hp26,hpmod,show 1+1≠n by omega,WindowKind.allowedLayer,WindowKind.layerImage]
      · simp [h0,h1,hp26,hpmod,show 1+1≠n by omega,WindowKind.allowedLayer,WindowKind.layerImage];omega

end HyperbolicBugma.GlobalTransport

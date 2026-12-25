import PackedWireList
namespace HyperbolicBugma.StripCrossingView
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedWireList
open HyperbolicBugma.StripLayout HyperbolicBugma.StripRoutes HyperbolicBugma.RouteContraction

/-- A true four-arm crossing has two independent abstract channel nodes.
The two cut carriers facing the same channel have the same logical node.
Returning to the same cut and passing to the opposite cut therefore both
preserve its logical location; changing channel is forbidden. -/
def channelNode (p : Nat×Nat) (i : Fin 4) : Node :=
  if i.val%2=0 then .ver p else .hor p

theorem channel_opposite (p : Nat×Nat) (i : Fin 4) :
    channelNode p (opposite i)=channelNode p i := by
  have he : ∀ j : Fin 4,(opposite j).val%2=j.val%2 := by decide
  simp [channelNode,he i]

theorem channel_same_iff (p : Nat×Nat) (i j : Fin 4) :
    channelNode p i=channelNode p j↔i.val%2=j.val%2 := by
  unfold channelNode
  have hi : i.val%2=0∨i.val%2=1 := by omega
  have hj : j.val%2=0∨j.val%2=1 := by omega
  rcases hi with hi|hi <;> rcases hj with hj|hj <;> simp [hi,hj]

def adjacentNode (p : Nat×Nat) (i : Fin 4) : Node :=
  if i.val=0 then .ver (p.1,p.2+1)
  else if i.val=1 then .hor (p.1+1,p.2)
  else if i.val=2 then .ver (p.1,p.2-1)
  else .hor (p.1-1,p.2)

structure CrossingAt {S : Instance} {w : Nat} (B : Bandwidth S w) (p : Nat×Nat) where
  horizontal : PackedWire B
  vertical : PackedWire B
  different : horizontal≠vertical
  h : H horizontal.val p
  v : V vertical.val p

theorem crossing_strict {S : Instance} {w : Nat} (hS : Valid S) {B : Bandwidth S w}
    {p : Nat×Nat} (C : CrossingAt B p) :
    x C.horizontal.val.lo<p.1∧p.1<x C.horizontal.val.hi∧3<p.2∧p.2<row C.vertical.val :=
  crossing_interior (packed_disjoint hS B C.different) C.h C.v

theorem crossing_vertical_end {S : Instance} {w : Nat} {B : Bandwidth S w}
    {p : Nat×Nat} (C : CrossingAt B p) :
    ∃ q, End C.vertical.val q ∧ x q=p.1 := by
  rcases C.v.1 with hl|hh
  · exact ⟨C.vertical.val.lo,Or.inl rfl,hl.symm⟩
  · exact ⟨C.vertical.val.hi,Or.inr rfl,hh.symm⟩

/-- Each of the four physical approaches has exactly its declared
adjacent abstract wire movement. No diagonal or T-junction is created by
replacing a crossing point with the genuine opposite-channel module. -/
theorem crossing_approach {S : Instance} {w : Nat} (hS : Valid S) {B : Bandwidth S w}
    {p : Nat×Nat} (C : CrossingAt B p) (i : Fin 4) :
    ∃ z : PackedWire B, Move z.val (channelNode p i) (adjacentNode p i) := by
  rcases p with ⟨px,py⟩
  obtain ⟨hxl,hxr,hyl,hyr⟩:=crossing_strict hS C
  obtain ⟨q,hq,hx⟩:=crossing_vertical_end C
  have hy : py=row C.horizontal.val := C.h.1
  have hi : i.val=0∨i.val=1∨i.val=2∨i.val=3 := by omega
  rcases hi with hi|hi|hi|hi
  · refine ⟨C.vertical,?_⟩
    have hstep : Forward C.vertical.val (.ver (x q,py)) (.ver (x q,py+1)) :=
      Forward.vert (p:=q) (k:=py) hq (by omega) (by omega)
    exact Or.inl (by simpa [channelNode,adjacentNode,hi,hx] using hstep)
  · refine ⟨C.horizontal,?_⟩
    have hstep : Forward C.horizontal.val (.hor (px,row C.horizontal.val)) (.hor (px+1,row C.horizontal.val)) :=
      Forward.horiz (w:=C.horizontal.val) (k:=px) (by omega) (by omega)
    exact Or.inl (by simpa [channelNode,adjacentNode,hi,←hy] using hstep)
  · refine ⟨C.vertical,?_⟩
    have hstep : Forward C.vertical.val (.ver (x q,py-1)) (.ver (x q,py-1+1)) :=
      Forward.vert (p:=q) (k:=py-1) hq (by omega) (by omega)
    have he : py-1+1=py := by omega
    exact Or.inr (by simpa [channelNode,adjacentNode,hi,hx,he] using hstep)
  · refine ⟨C.horizontal,?_⟩
    have hstep : Forward C.horizontal.val (.hor (px-1,row C.horizontal.val)) (.hor (px-1+1,row C.horizontal.val)) :=
      Forward.horiz (w:=C.horizontal.val) (k:=px-1) (by omega) (by omega)
    have he : px-1+1=px := by omega
    exact Or.inr (by simpa [channelNode,adjacentNode,hi,←hy,he] using hstep)

end HyperbolicBugma.StripCrossingView

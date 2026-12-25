import AtlasFrame
import FrameWindow
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalTransport

/-- An ordered-chart change, preserving local four-direction coordinates.
The true map is specified on exact centers and all three frame columns. -/
structure ChartMove where
  pt : Vec→Vec
  frm : Frame→Frame
  inj : ∀ x y,pt x=pt y→x=y
  center : ∀ F,(frm F).c0=pt F.c0
  neighbors : ∀ F,neighborsOf (frm F)=(neighborsOf F).map pt
  shift_eq : ∀ F v,shift (frm F) v=pt (shift F v)

def chartId : ChartMove := ⟨id,id,fun _ _ h=>h,fun _=>rfl,fun _=>by simp,fun _ _=>rfl⟩

def chartShift (F : Frame) (h : ∀ x y,shift F x=shift F y→x=y) : ChartMove :=
  ⟨shift F,compose F,h,fun _=>rfl,neighbors_shift F,fun H v=>(shift_compose F H v).symm⟩

def chartForward : ChartMove := chartShift frame (fun _ _ h=>shift_injective h)
def chartBackward : ChartMove := chartShift inverse (fun x y h=>by
  have hh:=congrArg (shift frame) h
  simpa only [shift_inverse_r] using hh)

def chartComp (A B : ChartMove) : ChartMove where
  pt:=A.pt ∘ B.pt
  frm:=A.frm ∘ B.frm
  inj:=fun _ _ h=>B.inj _ _ (A.inj _ _ h)
  center:=fun F=>by simp only [Function.comp_apply,A.center,B.center]
  neighbors:=fun F=>by simp only [Function.comp_apply,A.neighbors,B.neighbors,List.map_map]
  shift_eq:=fun F v=>by simp only [Function.comp_apply,A.shift_eq,B.shift_eq]

def chartPower : Nat→ChartMove
  | 0=>chartId
  | j+1=>chartComp chartForward (chartPower j)

theorem chartPower_pt (j : Nat) (x : Vec) : (chartPower j).pt x=iterate frame j x := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [chartPower,chartComp,chartForward,chartShift,iterate,ih]

theorem chartPower_frm (j : Nat) (F : Frame) : (chartPower j).frm F=movedFrame j F := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [chartPower,chartComp,chartForward,chartShift,movedFrame,ih]

inductive WindowKind where
  | first
  | middle (j : Nat)
  | single (j : Nat)
  | last
  deriving DecidableEq

def WindowKind.chart (kind : WindowKind) (n : Nat) : ChartMove := match kind with
  | .first=>chartId
  | .middle j=>chartPower j
  | .single j=>chartPower j
  | .last=>chartComp (chartPower (n-3)) chartBackward

def WindowKind.good (kind : WindowKind) (n : Nat) : Prop := match kind with
  | .first=>True
  | .middle j=>j+1≤n-3
  | .single j=>j≤n-3
  | .last=>True

def WindowKind.query (kind : WindowKind) (x : Vec) : Prop := match kind with
  | .first=>firstQuery x
  | .middle _=>middleQuery x
  | .single _=>middleZone x
  | .last=>lastQuery x

theorem WindowKind.mem_iff {kind : WindowKind} {n : Nat} (hg : kind.good n)
    {x : Vec} (hx : kind.query x) : x∈periodicMap 4 ↔ (kind.chart n).pt x∈periodicMap n := by
  cases kind with
  | first=>exact first_query_membership hx 4 n
  | middle j=>
    change x∈periodicMap 4 ↔ (chartPower j).pt x∈periodicMap n
    rw [chartPower_pt]
    exact middle_query_membership hx (n:=4) (j:=0) (by omega) hg
  | single j=>
    change x∈periodicMap 4 ↔ (chartPower j).pt x∈periodicMap n
    rw [chartPower_pt]
    exact (middle_zone (n:=4) (j:=0) hx (by omega)).trans (middle_zone hx hg).symm
  | last=>
    change x∈periodicMap 4 ↔ (chartPower (n-3)).pt (shift inverse x)∈periodicMap n
    rw [chartPower_pt]
    have hh := last_query_membership hx 4 n
    simpa [iterate,shift_inverse_r] using hh

theorem WindowKind.frame_mem {kind : WindowKind} {n : Nat} (hg : kind.good n)
    {F : Frame} (hF : F∈periodicFrames 4) (hx : kind.query F.c0) :
    (kind.chart n).frm F∈periodicFrames n := by
  cases kind with
  | first=>exact first_frame_window hF hx n
  | middle j=>
    change (chartPower j).frm F∈periodicFrames n
    rw [chartPower_frm]
    exact middle_frame_window hF hx hg
  | single j=>
    change (chartPower j).frm F∈periodicFrames n
    rw [chartPower_frm]
    exact single_frame_window hF hx hg
  | last=>
    change (chartPower (n-3)).frm (compose inverse F)∈periodicFrames n
    rw [chartPower_frm]
    exact last_frame_window hF hx n

/-- The whole reference row's swept local coordinates are transported by
the same chart motion when its ordered frame is replaced by the image. -/
theorem baseTransform_chart (A : ChartMove) (F : Frame) (fs ts : Array Frame)
    (ix jx : Index) (i j d h : Nat) (v : Vec) :
    baseTransform (fastRow ts jx j (A.frm F)) d h v=
      A.pt (baseTransform (fastRow fs ix i F) d h v) := by
  simp [baseTransform,frameOf_fastRow,A.shift_eq]

end HyperbolicBugma.GlobalGeometry

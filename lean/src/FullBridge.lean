import FullRules
import RoomTransport

/-! Direct static comparison of complete typed rules against the previously
verified narrow rule model on the original 288 one-heart configurations.
This is not an assertion that those fixtures exercise every enemy type. -/
namespace HyperbolicBugma.FullBridge
open HyperbolicBugma.FullState
open HyperbolicBugma.RoomTransport

def boardOf : (n : Nat) → List HyperbolicBugma.Game.Entity → Option (HyperbolicBugma.Board n)
  | 0,[] => some .nil
  | n+1,e::es => do
    let c ← fromId e.id (face e.h)
    let b ← boardOf n es
    pure (.cons c b)
  | _,_ => none

def stateOf (n : Nat) (s : HyperbolicBugma.Game.State) : Option (State n) := do
  if h : s.player<n then
    if ht : s.status<3 then
      let b ← boardOf n s.cells.toList
      return ⟨b,⟨s.player,h⟩,0,0,⟨s.status,ht⟩⟩
    else none
  else none

def stateAgreement {n : Nat} (s : Option (State n)) (t : Option HyperbolicBugma.Game.State) : Bool :=
  match s,t with
  | none,none => true
  | some a,some b => stateOf n b=some a
  | _,_ => false

def adaptGeometry (g : HyperbolicBugma.Game.Geometry) : HyperbolicBugma.FullRules.Geometry g.rows.size :=
  ⟨fun p d => do
      let (q,h) ← HyperbolicBugma.Game.step g p.val d.val
      if hq : q<g.rows.size then some (⟨q,hq⟩,face h) else none,
    fun p d h k =>
      ((g.sweep p.val d.val h.val k).getD []).map fun e =>
        ⟨e.cell.bind (fun q => if hq : q<g.rows.size then some ⟨q,hq⟩ else none),
          e.port.map face,e.rank,e.rankEnd⟩,
    fun _=> none⟩

def maskCompare (s : Stencil) (m : Nat) : Bool :=
  let g := geometryOf (maskFrames s m)
  let h := adaptGeometry g
  match fixture g 0 s.h with
  | none => false
  | some u =>
    match stateOf g.rows.size u,HyperbolicBugma.Game.transition g u s.d with
    | some v,.ok t => stateAgreement (HyperbolicBugma.FullRules.transition h v (face s.d)) t
    | _,_ => false

def bridgeMasks : Bool :=
  stencils.all fun s=> (List.range (2^(extra s).length)).all (maskCompare s)

theorem bridge_masks : bridgeMasks=true := by native_decide

theorem mask_agreement {s : Stencil} {m : Nat} (hs : s∈stencils) (hm : m<2^(extra s).length) :
    maskCompare s m=true := by
  have h := List.all_eq_true.mp (show bridgeMasks=true from bridge_masks) s hs
  exact List.all_eq_true.mp h m (List.mem_range.mpr hm)

end HyperbolicBugma.FullBridge

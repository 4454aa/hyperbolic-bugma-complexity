import WorldWireCompute
import WordPointTemplates
import HashedWorldSafety
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness HyperbolicBugma.FramePorts
open HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.BaseAlgebra HyperbolicBugma.CenteredBalls
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

/-- Direction templates avoid computing identical huge-frame contact
transforms separately for safety and openness. This is exact over Z[phi]. -/
def directWorldPoints (F : Frame) (d : Nat) : List Vec :=
  (pointTemplates[d%4]!).map (shift F)

theorem directWorldPoints_eq {F : Frame} {d : Nat} (hg : gramValid F=true) (hd : d<4) :
    directWorldPoints F d=wordPoints F d := by
  unfold directWorldPoints
  rw [Nat.mod_eq_of_lt hd,show d=4*0+d by simp,pointTemplate_at (by decide : 0<4) hd]
  have he := chart_wordPoints (chartShift F (fun _ _ h=>shift_inj_frame _ hg h))
    (wordRotation 0) d
  have h0 : wordRotation 0=unitFrame:=rfl
  rw [h0] at he
  simpa [chartShift,compose_unit_right] using he.symm

def worldParkIndex : Index := parkIndex parkedCells

def fastWorldPointSafe (gi : Nat) (x : Vec) : Bool :=
  wordAllowed gi x && !(worldParkIndex.get? x).isSome &&
  x != goalCells[0]! && x != goalCells[1]!

theorem fastWorldPointSafe_eq (gi : Nat) : fastWorldPointSafe gi=worldWirePointSafe gi := by
  funext x
  unfold fastWorldPointSafe worldWirePointSafe worldParkIndex
  rw [parkIndex_eq]

def directWorldAction (idx : Index) (gi : Nat) (F : Frame) (d : Nat) : Bool :=
  if d<4 then
    let xs:=directWorldPoints F d
    xs.all (fastWorldPointSafe gi) &&
    (xs.take 4).all (fun x=>(idx.get? x).isSome) &&
    ((xs.drop 5).all (fun x=>(idx.get? x).isSome && (x==xs[1]! || x != xs[2]!)))
  else false

theorem directWorldAction_eq {F : Frame} (hg : gramValid F=true) (idx : Index) (gi d : Nat) :
    directWorldAction idx gi F d=worldWireAction idx gi F d := by
  unfold directWorldAction worldWireAction
  by_cases h:d<4
  · simp only [h,if_true,decide_true,Bool.true_and,directWorldPoints_eq hg h,fastWorldPointSafe_eq]
    unfold wordPoints worldWireActionOpen
    by_cases hd : d%2=1
    · simp [hd,HyperbolicBugma.GoalSpur.sideContacts,Bool.and_assoc]
    · simp [hd,Bool.and_assoc]
  · simp [h]

def directWorldRun (idx : Index) (gi : Nat) (F : Frame) : List Nat→Option Frame
  | []=>some F
  | d::ds=>if directWorldAction idx gi F d then directWorldRun idx gi (nextFrame F d) ds else none

theorem directWorldRun_eq {F : Frame} (hg : gramValid F=true) (idx : Index) (gi : Nat) (ds : List Nat) :
    directWorldRun idx gi F ds=worldWireRun idx gi F ds := by
  induction ds generalizing F with
  | nil=>rfl
  | cons d ds ih=>
    simp only [directWorldRun,worldWireRun,directWorldAction_eq hg]
    by_cases he : worldWireAction idx gi F d=true
    · have hd := he
      simp only [worldWireAction,Bool.and_eq_true,decide_eq_true_eq] at hd
      rw [if_pos he,if_pos he]
      exact ih (nextFrame_gram F ⟨d,hd.1.1⟩ hg)
    · rw [if_neg he,if_neg he]

def directWorldOne (idx : Index) (c : SafeWireWord) : Bool :=
  match ownerGroup c.src with
  | none=>false
  | some gi=>
    decide (c.src/2<32 ∧ c.dst/2<32) &&
    (directWorldRun idx gi (wireRefFrame (c.src/2)) c.dirs == some (wireRefFrame (c.dst/2)))

theorem directWorldOne_eq (hf : (List.range 32).all wireRefFrameOK=true)
    (idx : Index) (c : SafeWireWord) : directWorldOne idx c=worldWireOne idx c := by
  unfold directWorldOne worldWireOne
  cases h:ownerGroup c.src
  · rfl
  · by_cases he:c.src/2<32 ∧ c.dst/2<32
    · have hF:=List.all_eq_true.mp hf (c.src/2) (List.mem_range.mpr he.1)
      simp only [wireRefFrameOK,Bool.and_eq_true] at hF
      dsimp only
      rw [directWorldRun_eq hF.1.1.1]
    · simp [he]

def directWorldWordsCheck : Bool :=
  (List.range 32).all wireRefFrameOK && safeWireWords.all (directWorldOne worldWireMap)

theorem directWorldWordsCheck_eq : directWorldWordsCheck=worldWireChecked := by
  unfold directWorldWordsCheck worldWireChecked
  by_cases h:(List.range 32).all wireRefFrameOK=true
  · simp only [h,Bool.true_and,show directWorldOne worldWireMap=worldWireOne worldWireMap from funext (directWorldOne_eq h _)]
  · have h':(List.range 32).all wireRefFrameOK=false:=by cases hB:(List.range 32).all wireRefFrameOK <;> simp_all
    simp [h']
end HyperbolicBugma.GlobalTransport

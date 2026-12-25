import FullBallManeuvers
namespace HyperbolicBugma.ManeuverPrefix
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport
open HyperbolicBugma.ManeuverBall HyperbolicBugma.FullBallManeuvers

theorem poseRun_append (g:Geometry) (u:Nat×Nat) (a b:List Nat) :
    poseRun g u (a++b)=(poseRun g u a).bind (fun v=>poseRun g v b) := by
  induction a generalizing u with
  | nil=>rfl
  | cons d ds ih=>
    simp only [List.cons_append,poseRun]
    cases he:poseStep g u.1 u.2 d with
    | none=>rfl
    | some v=>exact ih v

theorem prefix_run {g:Geometry} {u v:Nat×Nat} {ds:List Nat}
    (H:poseRun g u ds=some v) (k:Nat) :
    ∃ q,poseRun g u (ds.take k)=some q := by
  have H':poseRun g u ((ds.take k)++ds.drop k)=some v:=by simpa using H
  rw [poseRun_append] at H'
  cases he:poseRun g u (ds.take k) with
  | none=>simp [he] at H'
  | some q=>exact ⟨q,rfl⟩

/-- Use two short quarter turns for the half-turn, to stay closer to
the maneuver center rather than taking the shortest raw action word. -/
def smallOrientWord (h k:Nat) : List Nat :=
  match (k+4-h)%4 with
  | 0=>[]
  | 1=>[0,3,2,1,0]
  | 2=>[0,3,2,1,0,0,3,2,1,0]
  | _=>[0,1,2,3,0]

def checkSmallOrient : Bool :=
  (List.range 4).all (fun h=>(List.range 4).all (fun k=>
    poseRun maneuverG (center,h) (smallOrientWord h k) == some (center,k)))
set_option maxHeartbeats 0 in
theorem small_orient_checked : checkSmallOrient=true := by native_decide

theorem small_orientation_word {h k:Nat} (hh:h<4) (hk:k<4) :
    poseRun maneuverG (center,h) (smallOrientWord h k)=some (center,k) :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp small_orient_checked h (List.mem_range.mpr hh)) k (List.mem_range.mpr hk))

theorem small_orientation_dirs (h k:Nat) : ∀ d∈smallOrientWord h k,d<4 := by
  unfold smallOrientWord
  split <;> simp <;> omega

/-- All chosen orientation words keep the hero in the 2-ball around
the maneuver center. This leaves a radius 5 vacancy condition for
the radius-3 action footprints of these intermediate poses. -/
def checkPrefixRadius : Bool :=
  (List.range 4).all fun h=>(List.range 4).all fun k=>
    let ds:=smallOrientWord h k
    (List.range (ds.length+1)).all fun n=>
      match poseRun maneuverG (center,h) (ds.take n) with
      | none=>false
      | some (q,_)=>q<ball3.toArray.size && (ball2.map Frame.c0).contains ball3.toArray[q]!.c0

set_option maxHeartbeats 0 in
theorem prefix_radius_checked : checkPrefixRadius=true := by native_decide

theorem prefix_radius {h k n:Nat} (hh:h<4) (hk:k<4) (hn:n≤(smallOrientWord h k).length)
    {q j:Nat} (H:poseRun maneuverG (center,h) ((smallOrientWord h k).take n)=some (q,j)) :
    q<ball3.toArray.size∧ball3.toArray[q]!.c0∈ball2.map Frame.c0 := by
  have ha:=List.all_eq_true.mp prefix_radius_checked h (List.mem_range.mpr hh)
  have hb:=List.all_eq_true.mp ha k (List.mem_range.mpr hk)
  have hc:=List.all_eq_true.mp hb n (List.mem_range.mpr (by omega))
  rw [H] at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hc
  exact hc

end HyperbolicBugma.ManeuverPrefix

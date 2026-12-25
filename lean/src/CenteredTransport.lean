import AllCenters

namespace HyperbolicBugma.CenteredBalls
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.LocalGeometry
open HyperbolicBugma.RoomTransport HyperbolicBugma.StraightFrames HyperbolicBugma.GramInverse
open HyperbolicBugma.CoefficientBound HyperbolicBugma.FramePorts HyperbolicBugma.FrameUniqueness HyperbolicBugma.BoundedCenterSearch HyperbolicBugma.CenterLattice HyperbolicBugma.AllCenters

theorem prepend_frame (d : Fin 4) (ds : List (Fin 4)) :
    follow origin (d::ds)=compose (boost d) (follow origin ds) := by
  change follow (compose unitFrame (boost d)) ds=_
  rw [compose_unit_left,←compose_unit_right (boost d),follow_compose,compose_unit_right]
  rfl

theorem shift_word_sheet (ds : List (Fin 4)) {v : Vec} (hv : dot v v=Phi.one) (hp : v.k.positive=true) :
    dot (shift (follow origin ds) v) (shift (follow origin ds) v)=Phi.one ∧
     (shift (follow origin ds) v).k.positive=true := by
  induction ds with
  | nil =>
    change dot (shift unitFrame v) (shift unitFrame v)=Phi.one ∧ (shift unitFrame v).k.positive=true
    rw [shift_unit]; exact ⟨hv,hp⟩
  | cons d ds ih =>
    rw [prepend_frame,←shift_compose]
    exact ⟨(shift_boost_norm d _).trans ih.1,shift_boost_pos d ih.1 ih.2⟩

def invWords : List (Fin 4) → Vec → Vec
  | [],v => v
  | d::ds,v => invWords ds (reduce d v)

theorem invWords_right (ds : List (Fin 4)) (v : Vec) :
    shift (follow origin ds) (invWords ds v)=v := by
  induction ds generalizing v with
  | nil =>
    change shift unitFrame v=v
    exact shift_unit _
  | cons d ds ih =>
    rw [prepend_frame,←shift_compose]
    change shift (boost d) (shift (follow origin ds) (invWords ds (reduce d v)))=v
    rw [ih]
    exact inverseShift_right _ _ (boost_gram d)

theorem shift_inj_frame (F : Frame) (hg : gramValid F=true) {u v : Vec}
    (h : shift F u=shift F v) : u=v := by
  have hh:=congrArg (shift (invFrame F)) h
  rw [shift_compose,invFrame_left F hg,shift_unit,shift_compose,invFrame_left F hg,shift_unit] at hh
  exact hh

theorem invWords_eq (ds : List (Fin 4)) (v : Vec) :
    invWords ds v=HyperbolicBugma.RoomSweep.inverseShift (follow origin ds) v := by
  have hg := (follow_frame_valid origin ds origin_gram origin_det).1
  apply shift_inj_frame _ hg
  rw [invWords_right,inverseShift_right _ _ hg]

theorem inv_word_sheet (ds : List (Fin 4)) (v : Vec) (hv : dot v v=Phi.one) (hp : v.k.positive=true) :
    dot (invWords ds v) (invWords ds v)=Phi.one ∧ (invWords ds v).k.positive=true := by
  induction ds generalizing v with
  | nil => exact ⟨hv,hp⟩
  | cons d ds ih =>
    exact ih _ ((reduce_norm d v).trans hv) (reduce_positive d hv hp)

theorem invWords_time (ds : List (Fin 4)) (v : Vec) :
    (invWords ds v).k=dot (follow origin ds).c0 v := by
  rw [invWords_eq]
  rfl

end HyperbolicBugma.CenteredBalls

import FermiLocalExtension

namespace HyperbolicBugma.CardinalRayGap
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.ExactVoronoi HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FermiFieldOrder HyperbolicBugma.FermiStrip HyperbolicBugma.LorentzCone
open HyperbolicBugma.FermiTemplateWindow HyperbolicBugma.FermiNearestRoute HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiAdvance HyperbolicBugma.FermiBoost HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.FermiHorizontalMetric HyperbolicBugma.FermiHorizontalPoint HyperbolicBugma.FermiHorizontalPointValid
open HyperbolicBugma.FermiHorizontalListSplit HyperbolicBugma.FermiHorizontalPointClose
open HyperbolicBugma.FermiHighRowCrossing HyperbolicBugma.FermiLocalCoordinates
open HyperbolicBugma.FermiRightEndpoint HyperbolicBugma.FermiMirroredShoulder HyperbolicBugma.FermiMarginMonotone
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.MetricDiscretization HyperbolicBugma.RoomTransport
open HyperbolicBugma.FermiHorizontalAttachSplit HyperbolicBugma.FermiTrimmedRoute HyperbolicBugma.FermiIncident
open HyperbolicBugma.ActualRoomSeparation HyperbolicBugma.FermiEdges HyperbolicBugma.FermiHorizontalSplice
open HyperbolicBugma.FermiOppositeClear HyperbolicBugma.FermiTemplateSize


open HyperbolicBugma.FermiFarIntervals HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumnLine
open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiElevationClear HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)


open HyperbolicBugma.FermiGridSources (line_c_monoN)
open HyperbolicBugma.FermiStripClearance (line_axis_distance)
open HyperbolicBugma.FermiAxisNearest


open HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiVerticalRoute


open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FiniteRouteList
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualArmTransport HyperbolicBugma.CutArmRay
open HyperbolicBugma.FermiEdges HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames


open HyperbolicBugma.FermiRayRoutes HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiShoulderShell
open HyperbolicBugma.ActualArmTransport (transport_route shift_close shift_future)
open HyperbolicBugma.OriginGuard (far_symm)
open HyperbolicBugma.ActualRoomSeparation (shift_unit_center)


open HyperbolicBugma.FermiLocalExtension
open HyperbolicBugma.RoomSweep HyperbolicBugma.FrameUniqueness

theorem cardinal_ray_vec (i : Nat) : eastCenter i=⟨(axis i).c,(axis i).s,Phi.zero⟩ := by
  rw [ray_anchor]
  unfold anchor fermi
  change (⟨(axis i).c.mul Phi.one,(axis i).s.mul Phi.one,(axis i).d.mul Phi.zero⟩ : Vec)=_
  rw [pmul_one,pmul_one,FermiStrip.pmul_zero]

theorem different_rotated_dot (s t : Fin 4) (hst : s≠t) (a b x y : Phi) (hx : NN x) (hy : NN y) :
    Le (a.mul b) (dot (shift (cardFrame s) ⟨a,x,Phi.zero⟩) (shift (cardFrame t) ⟨b,y,Phi.zero⟩)) := by
  rcases cardinal_cases s with rfl|rfl|rfl|rfl <;>
    rcases cardinal_cases t with rfl|rfl|rfl|rfl
  · exact False.elim (hst rfl)
  · have he : dot (shift (cardFrame 0) ⟨a,x,Phi.zero⟩) (shift (cardFrame 1) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · have he : dot (shift (cardFrame 0) ⟨a,x,Phi.zero⟩) (shift (cardFrame 2) ⟨b,y,Phi.zero⟩)=(a.mul b).add (phi.mul (x.mul y)) := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    unfold Le
    rw [normSum_sub]
    exact nn_mul (Or.inr (by decide : phi.positive=true)) (nn_mul hx hy)
  · have he : dot (shift (cardFrame 0) ⟨a,x,Phi.zero⟩) (shift (cardFrame 3) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · have he : dot (shift (cardFrame 1) ⟨a,x,Phi.zero⟩) (shift (cardFrame 0) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · exact False.elim (hst rfl)
  · have he : dot (shift (cardFrame 1) ⟨a,x,Phi.zero⟩) (shift (cardFrame 2) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · have he : dot (shift (cardFrame 1) ⟨a,x,Phi.zero⟩) (shift (cardFrame 3) ⟨b,y,Phi.zero⟩)=(a.mul b).add (phi.mul (x.mul y)) := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    unfold Le
    rw [normSum_sub]
    exact nn_mul (Or.inr (by decide : phi.positive=true)) (nn_mul hx hy)
  · have he : dot (shift (cardFrame 2) ⟨a,x,Phi.zero⟩) (shift (cardFrame 0) ⟨b,y,Phi.zero⟩)=(a.mul b).add (phi.mul (x.mul y)) := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    unfold Le
    rw [normSum_sub]
    exact nn_mul (Or.inr (by decide : phi.positive=true)) (nn_mul hx hy)
  · have he : dot (shift (cardFrame 2) ⟨a,x,Phi.zero⟩) (shift (cardFrame 1) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · exact False.elim (hst rfl)
  · have he : dot (shift (cardFrame 2) ⟨a,x,Phi.zero⟩) (shift (cardFrame 3) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · have he : dot (shift (cardFrame 3) ⟨a,x,Phi.zero⟩) (shift (cardFrame 0) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · have he : dot (shift (cardFrame 3) ⟨a,x,Phi.zero⟩) (shift (cardFrame 1) ⟨b,y,Phi.zero⟩)=(a.mul b).add (phi.mul (x.mul y)) := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    unfold Le
    rw [normSum_sub]
    exact nn_mul (Or.inr (by decide : phi.positive=true)) (nn_mul hx hy)
  · have he : dot (shift (cardFrame 3) ⟨a,x,Phi.zero⟩) (shift (cardFrame 2) ⟨b,y,Phi.zero⟩)=a.mul b := by
      apply phi_ext <;> simp [cardFrame,rotationFrame,RoomSweep.rotate,RoomSweep.rotateOnce,RoomSweep.neg,pneg,
        shift,Vec.add,Vec.scale,dot,phi,Phi.mul,Phi.add,Phi.sub,Phi.one,Phi.zero,unitK,unitX,unitY,
        Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_add,Int.add_mul,Int.mul_comm] <;> omega
    rw [he]
    exact le_refl _
  · exact False.elim (hst rfl)

theorem different_cardinal_far {s t : Fin 4} (hst : s≠t) {i j : Nat} {T L : Int}
    (hT : 0<T) (hL : 0<L) (hTL : L<T*T)
    (hi : ¬closeSq T unitK (shift (cardFrame s) (eastCenter i)))
    (hj : ¬closeSq T unitK (shift (cardFrame t) (eastCenter j))) :
    ¬closeSq L (shift (cardFrame s) (eastCenter i)) (shift (cardFrame t) (eastCenter j)) := by
  have hs:=card_frame_valid s
  have ht:=card_frame_valid t
  have hi' : ¬closeSq T unitK (eastCenter i) := by
    intro h
    have h':=(shift_close (cardFrame s) hs.1 unitK (eastCenter i) T).mpr h
    rw [card_origin] at h'
    exact hi h'
  have hj' : ¬closeSq T unitK (eastCenter j) := by
    intro h
    have h':=(shift_close (cardFrame t) ht.1 unitK (eastCenter j) T).mpr h
    rw [card_origin] at h'
    exact hj h'
  have h1:=le_mul (ray_radius_lower hT hi') (ray_radius_lower hT hj')
    (integer_nn T (by omega)) (Or.inr (axis i).cpos)
  rw [z_mul] at h1
  have h2:=different_rotated_dot s t hst (axis i).c (axis j).c (axis i).s (axis j).s (axis_nonneg_s i) (axis_nonneg_s j)
  rw [←cardinal_ray_vec i,←cardinal_ray_vec j] at h2
  have hgap:=lt_trans_le (lt_z hTL) (le_trans h1 h2)
  intro hc
  have hiN : dot (shift (cardFrame s) (eastCenter i)) (shift (cardFrame s) (eastCenter i))=Phi.one := by
    rw [dot_shift _ _ _ hs.1]; exact (ray_actual i).1
  have hjN : dot (shift (cardFrame t) (eastCenter j)) (shift (cardFrame t) (eastCenter j))=Phi.one := by
    rw [dot_shift _ _ _ ht.1]; exact (ray_actual j).1
  have hiF:=shift_future _ hs.1 hs.2.2 (ray_actual i).2
  have hjF:=shift_future _ ht.1 ht.2.2 (ray_actual j).2
  have hle:=close_center_le hiF hjF hiN hjN hL hc
  have hbad:=lt_trans_le hgap hle
  unfold Lt at hbad
  rw [show (Z L).sub (Z L)=Phi.zero by apply phi_ext <;> simp [Z,Phi.sub,Phi.zero]] at hbad
  contradiction

end HyperbolicBugma.CardinalRayGap

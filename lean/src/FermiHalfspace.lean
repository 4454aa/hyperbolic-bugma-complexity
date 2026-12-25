import FermiMacroFrames

namespace HyperbolicBugma.FermiHalfspace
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

open HyperbolicBugma.CardinalRayGap HyperbolicBugma.FermiAllColumns
open HyperbolicBugma.FermiLocalCoordinates HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse
open HyperbolicBugma.FramePorts HyperbolicBugma.StraightFrames
open HyperbolicBugma.FrameUniqueness (rotationFrame)
open HyperbolicBugma.ActualRouteFrames (frameValid)


def projX (v : Vec) : Vec := ⟨v.k,Phi.zero,v.y⟩

theorem proj_norm (u : Vec) : dot (projX u) (projX u)=(dot u u).add (phi.mul (AddressCoefficients.sq u.x)) := by
  unfold projX dot AddressCoefficients.sq
  simp only [FermiStrip.pmul_zero,FermiStrip.padd_zero,pmul_comm Phi.zero,nn_zero_add,pmul_add]
  apply phi_ext <;> simp [Phi.add,Phi.sub] <;> omega

theorem proj_future {u : Vec} (hu : Future u) : Future (projX u) := by
  refine ⟨hu.1,?_⟩
  rw [proj_norm]
  exact positive_add_weak hu.2 (nn_mul (Or.inr (by decide)) (nn_square _))

theorem proj_norm_ge {u : Vec} (hu : dot u u=Phi.one) :
    Le Phi.one (dot (projX u) (projX u)) := by
  rw [proj_norm,hu]
  unfold Le
  rw [normSum_sub]
  exact nn_mul (Or.inr (by decide)) (nn_square _)

theorem dot_proj_self (u : Vec) : dot u (projX u)=dot (projX u) (projX u) := by
  unfold projX dot
  simp only [FermiStrip.pmul_zero,FermiStrip.padd_zero,pmul_comm Phi.zero,nn_zero_add]

theorem clear_axis_proj_large {L : Int} {u : Vec} (hL : 0≤L) (hu : Future u) (hn : dot u u=Phi.one)
    (hclear : ∀ v,Future v→v.x=Phi.zero→¬closeSq L u v) :
    Lt (Z (L*L)) (dot (projX u) (projX u)) := by
  have hv:=proj_future hu
  rcases positive_trichotomy ((dot (projX u) (projX u)).sub (Z (L*L))) with he|hp|hneg
  · exfalso
    apply hclear (projX u) hv rfl
    unfold closeSq
    rw [dot_proj_self,hn,pone_mul,AddressCoefficients.sq]
    have he' : (Z (L*L)).sub (dot (projX u) (projX u))=Phi.zero := by
      apply phi_ext
      · have hh:=congrArg Phi.a he; simp [Phi.sub,Phi.zero] at hh ⊢; omega
      · have hh:=congrArg Phi.b he; simp [Phi.sub,Phi.zero] at hh ⊢; omega
    exact le_mul_right (Or.inl he') (Or.inr hv.2)
  · exact hp
  · exfalso
    rw [neg_sub_swap] at hneg
    apply hclear (projX u) hv rfl
    unfold closeSq
    rw [dot_proj_self,hn,pone_mul,AddressCoefficients.sq]
    exact le_mul_right (Or.inr hneg) (Or.inr hv.2)

theorem projected_dot_sq_lower (u v : Vec) :
    Le ((dot (projX u) (projX u)).mul (dot (projX v) (projX v))) (AddressCoefficients.sq (dot (projX u) (projX v))) := by
  unfold Le
  rw [vertical_projection_gap (projX u) (projX v) rfl]
  change NN (phi.mul (((AddressCoefficients.sq Phi.zero).mul (dot (projX v) (projX v))).add _))
  rw [show AddressCoefficients.sq Phi.zero=Phi.zero by decide,pmul_comm Phi.zero,FermiStrip.pmul_zero,nn_zero_add]
  exact nn_mul (Or.inr (by decide)) (nn_square _)

theorem cross_side_dot_lower {u v : Vec} (hu : NN u.x) (hv : NN (pneg v.x)) :
    Le (dot (projX u) (projX v)) (dot u v) := by
  unfold Le projX dot
  simp only [FermiStrip.pmul_zero,FermiStrip.padd_zero,pmul_comm Phi.zero,nn_zero_add,pmul_add,pmul_sub]
  have he : ((u.k.mul v.k).sub ((phi.mul (u.x.mul v.x)).add (phi.mul (u.y.mul v.y)))).sub
      ((u.k.mul v.k).sub (phi.mul (u.y.mul v.y)))=phi.mul (u.x.mul (pneg v.x)) := by
    unfold pneg
    rw [pmul_sub,pmul_sub,FermiStrip.pmul_zero]
    simp only [FermiStrip.pmul_zero]
    apply phi_ext <;> simp [Phi.sub,Phi.add,Phi.zero] <;> omega
  rw [he]
  exact nn_mul (Or.inr (by decide)) (nn_mul hu hv)

theorem axis_side_retained {u v : Vec} {L : Int} (hL : 2≤L)
    (hu : Future u) (hv : Future v) (hun : dot u u=Phi.one) (hvn : dot v v=Phi.one)
    (hside : NN u.x) (he : closeSq 2 u v)
    (hclear : ∀ z,Future z→z.x=Phi.zero→¬closeSq L u z) : v.x.positive=true := by
  rcases positive_trichotomy v.x with hz|hp|hm
  · exfalso
    have hz' : NN (pneg v.x) := Or.inl (by rw [hz]; decide)
    have hgap:=clear_axis_proj_large (by omega) hu hun hclear
    have h1:=le_mul_left (proj_norm_ge hvn) (Or.inr (proj_future hu).2)
    rw [pmul_one] at h1
    have h2:=le_trans h1 (projected_dot_sq_lower u v)
    have h3:=le_sq (cross_side_dot_lower hside hz') (Or.inr (future_product (proj_future hu) (proj_future hv))) (Or.inr (future_product hu hv))
    have h4:=lt_trans_le hgap (le_trans h2 h3)
    unfold closeSq at he
    rw [hun,hvn,pmul_one,pmul_one] at he
    have h5:=le_z (Int.mul_self_le_mul_self (by decide : (0:Int)≤2) hL)
    have hbad:=lt_trans_le h4 (le_trans he h5)
    unfold Lt at hbad
    rw [show (Z (L*L)).sub (Z (L*L))=Phi.zero by apply phi_ext <;> simp [Phi.sub,Phi.zero]] at hbad
    contradiction
  · exact hp
  · exfalso
    have hz' : NN (pneg v.x) := Or.inr hm
    have hgap:=clear_axis_proj_large (by omega) hu hun hclear
    have h1:=le_mul_left (proj_norm_ge hvn) (Or.inr (proj_future hu).2)
    rw [pmul_one] at h1
    have h2:=le_trans h1 (projected_dot_sq_lower u v)
    have h3:=le_sq (cross_side_dot_lower hside hz') (Or.inr (future_product (proj_future hu) (proj_future hv))) (Or.inr (future_product hu hv))
    have h4:=lt_trans_le hgap (le_trans h2 h3)
    unfold closeSq at he
    rw [hun,hvn,pmul_one,pmul_one] at he
    have h5:=le_z (Int.mul_self_le_mul_self (by decide : (0:Int)≤2) hL)
    have hbad:=lt_trans_le h4 (le_trans he h5)
    unfold Lt at hbad
    rw [show (Z (L*L)).sub (Z (L*L))=Phi.zero by apply phi_ext <;> simp [Phi.sub,Phi.zero]] at hbad
    contradiction

end HyperbolicBugma.FermiHalfspace

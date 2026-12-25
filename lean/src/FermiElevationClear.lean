import FermiElevationLine

namespace HyperbolicBugma.FermiElevationClear
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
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



open HyperbolicBugma.FermiElevationLine HyperbolicBugma.FermiHighColumn HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)

/-- A fixed one-step gap in horizontal line coordinate becomes
    arbitrarily large at an elevated Fermi row, uniformly against every
    point of the other column. -/
theorem high_gap_far {t u r s : LinePoint} {K : Int} (hK : 0<K)
    (hg : Le (phi.mul (t.d.mul u.d)) (lineDot t u))
    (hr : Lt ((Z (2*K)).mul r.d) r.c) : farSq K (fermi t r) (fermi u s) := by
  let A:=t.d.mul u.d
  let B:=(lineDot t u).sub A
  have hA := positive_mul t.dpos u.dpos
  have hgap : Lt A ((Z 2).mul B) := by
    have h2:=le_mul_left hg (integer_nn 2 (by decide))
    have h1 : Lt ((Z 3).mul A) ((Z 2).mul (phi.mul A)) := by
      have h:=lt_mul_right (by unfold Lt; decide : Lt (Z 3) ((Z 2).mul phi)) hA
      rwa [pmul_assoc] at h
    have h3:=lt_trans_le h1 h2
    unfold B
    rw [pmul_sub]
    unfold Lt at *
    have he : (((Z 2).mul (lineDot t u)).sub ((Z 2).mul A)).sub A =
      ((Z 2).mul (lineDot t u)).sub ((Z 3).mul A) := by
      apply phi_ext <;> simp [Phi.sub,Phi.mul,Z] <;> omega
    rwa [he]
  have hB : B.positive=true := by
    have h:=lt_mul_right (by unfold Lt; decide : Lt Phi.one phi) hA
    rw [pone_mul] at h
    exact lt_trans_le h hg
  have h1:=lt_mul_left hr (positive_mul hA s.dpos)
  have h2:=lt_mul_right hgap (positive_mul r.cpos s.dpos)
  have h3:=le_mul_right (le_mul_left (line_c_ge_d s) (Or.inr r.cpos)) (Or.inr hB)
  have h4:=le_mul_left h3 (integer_nn 2 (by decide))
  have h5 : Lt ((Z 2).mul ((Z K).mul ((denom t r).mul (denom u s))))
      ((Z 2).mul ((r.c.mul s.c).mul B)) := by
    have he1 : (A.mul s.d).mul ((Z (2*K)).mul r.d)=
        (Z 2).mul ((Z K).mul ((denom t r).mul (denom u s))) := by
      unfold denom A
      rw [←z_mul]
      simp only [pmul_assoc,pmul_comm,pmul_left_comm]
    have he2 : (A.mul s.d).mul r.c=A.mul (r.c.mul s.d) := by simp only [pmul_assoc,pmul_comm,pmul_left_comm]
    rw [he1,he2] at h1
    have he3 : ((Z 2).mul B).mul (r.c.mul s.d)=
        (Z 2).mul ((r.c.mul s.d).mul B) := by simp only [pmul_assoc,pmul_comm,pmul_left_comm]
    rw [he3] at h2
    exact lt_trans_le (lt_trans_le h1 (lt_le h2)) h4
  have h6:=lt_cancel_left h5 (integer_pos 2 (by decide))
  have h7 : Le ((r.c.mul s.c).mul B) (dot (fermi t r) (fermi u s)) := by
    rw [fermi_dot]
    unfold B A
    have h := le_add_left (c:=((r.c.mul s.c).mul ((lineDot t u).sub (t.d.mul u.d))))
      (show Le Phi.zero ((t.d.mul u.d).mul (lineDot r s)) from by
        unfold Le
        rw [show ((t.d.mul u.d).mul (lineDot r s)).sub Phi.zero=((t.d.mul u.d).mul (lineDot r s)) by apply phi_ext <;> simp [Phi.sub,Phi.zero]]
        exact Or.inr (positive_mul hA (line_dot_pos r s)))
    simpa only [nn_zero_add,padd_comm] using h
  have h8:=lt_trans_le h6 h7
  have hp:=positive_mul (integer_pos K hK)
    (positive_mul (positive_mul t.dpos r.dpos) (positive_mul u.dpos s.dpos))
  have hsq:=lt_sq h8 hp (Or.inr (future_product (fermi_future t r) (fermi_future u s)))
  unfold farSq
  rw [fermi_norm,fermi_norm,sq_mul,sq_mul,z_sq] at *
  exact hsq

end HyperbolicBugma.FermiElevationClear

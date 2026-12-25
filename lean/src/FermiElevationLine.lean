import FermiHighColumn

namespace HyperbolicBugma.FermiElevationLine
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



open HyperbolicBugma.FermiHighColumn HyperbolicBugma.FermiUnitLine HyperbolicBugma.FermiFarColumn
open HyperbolicBugma.FermiStripClearance (translate_fermi ColTube)

theorem line_unit_axis_gap {i q : Nat} {t : LinePoint} (ht : UnitLine t) (hd : i+2≤q) :
    Le (phi.mul ((advanceN i t).d.mul (axis q).d))
      (lineDot (advanceN i t) (axis q)) := by
  let n:=q-i-1
  have hq : q=i+(n+1):=by dsimp [n]; omega
  have he : axis q=advanceN i (advanceN (n+1) axisOrigin) := by rw [hq,axis,advanceN_add]
  rw [he,dot_advanceN,advanceN_d,advanceN_d,advanceN_d]
  exact line_interval_gap n (by dsimp [n]; omega) t axisOrigin ht.2 unit_axis0.1

theorem line_axis_unit_gap {i q : Nat} {t : LinePoint} (ht : UnitLine t) (hd : q+1≤i) :
    Le (phi.mul ((axis q).d.mul (advanceN i t).d))
      (lineDot (axis q) (advanceN i t)) := by
  let n:=i-q
  have hi : i=q+n:=by dsimp [n]; omega
  have he : advanceN i t=advanceN q (advanceN n t) := by rw [hi,advanceN_add]
  rw [he,axis,dot_advanceN,advanceN_d,advanceN_d]
  have hn : 1≤n := by dsimp [n]; omega
  have h := advance_c_lower (advanceN (n-1) t) (advanceN_s_nonneg _ _ ht.1)
  have hc := le_trans (line_c_ge_d t) (advanceN_c_nondec (n-1) t ht.1)
  have h' := le_trans (le_mul_left hc (Or.inr (by decide : phi.positive=true))) h
  have hn' : n=(n-1)+1 :=by omega
  have heN := congrArg (fun m : Nat => advanceN m t) hn'
  change advanceN n t=advance (advanceN (n-1) t) at heN
  rw [←heN] at h'
  unfold lineDot axisOrigin
  simp only [pmul_one,pone_mul,FermiStrip.pmul_zero,pmul_comm Phi.zero]
  have he' : ((advanceN n t).c.sub Phi.zero)=(advanceN n t).c := by apply phi_ext <;> simp [Phi.sub,Phi.zero]
  simpa only [he',advanceN_d] using h'

theorem lineDot_symm (a b : LinePoint) : lineDot a b=lineDot b a := by
  unfold lineDot; rw [pmul_comm a.c b.c,pmul_comm a.s b.s]


end HyperbolicBugma.FermiElevationLine

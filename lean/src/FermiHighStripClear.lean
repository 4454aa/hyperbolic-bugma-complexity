import FermiElevationClear

namespace HyperbolicBugma.FermiHighStripClear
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

theorem high_unit_col_clear {i j q k : Nat} {R S L K : Int}
    (hR : 0≤R) (hS : 0≤S) (hL : 0≤L) (hK0 : 0<K)
    (hKS : 2*(2*R*L)*S≤K) (hK : 2*K<(2:Int)^k) (hj : 2*k≤j)
    (hOff : i+2≤q∨q+1≤i)
    {w z : Vec} (hw : UnitTube R i j w) (hz : HyperbolicBugma.FermiStripClearance.ColTube S q z) :
    ¬closeSq L w z := by
  obtain ⟨hwF,t,ht,hw⟩:=hw
  obtain ⟨hzF,r,hz⟩:=hz
  have htF:=fermi_future (advanceN i t) (axis j)
  have hrF:=fermi_future (axis q) r
  have hrow : Lt ((Z (2*K)).mul (axis j).d) (axis j).c := by
    have h:=advance_lower_long hj axisOrigin unit_axis0.1
    rw [axis_d,pmul_one]
    exact lt_trans_le (lt_z hK) (by change Le ((Z (2^k)).mul Phi.one) _ at h; rwa [pmul_one] at h)
  have hFar : farSq K (fermi (advanceN i t) (axis j)) (fermi (axis q) r) := by
    apply high_gap_far hK0 _ hrow
    rcases hOff with h|h
    · exact line_unit_axis_gap ht h
    · rw [lineDot_symm,pmul_comm (advanceN i t).d]
      exact line_axis_unit_gap ht h
  intro hwz
  have h1:=close_triangle (K:=R) (L:=L) htF hwF hzF (close_symm hw) hwz
  have h2:=close_triangle (K:=2*R*L) (L:=S) htF hzF hrF h1 hz
  have hnon : 0≤2*(2*R*L)*S := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) hL)) hS
  exact not_close_far hFar (close_mono htF hrF hnon hKS h2)


end HyperbolicBugma.FermiHighStripClear

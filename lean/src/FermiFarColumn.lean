import FermiFarColumnLine

namespace HyperbolicBugma.FermiFarColumn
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
open HyperbolicBugma.FermiGridSources (retreat_sample_s_nonpos)
open HyperbolicBugma.FermiStripClearance (translate_fermi)

def UnitTube (R : Int) (i j : Nat) (w : Vec) : Prop :=
  Future w ∧ ∃ t,UnitLine t ∧ closeSq R w (fermi (advanceN i t) (axis j))

theorem horizontal_mem_unit {j : Nat} {C R : Int}
    (hR : 192≤R) (hC : 0≤C) (hRC : 6144*C≤R)
    {w : Vec} (hw : Future w)
    (h : (∃ p∈samples j 0 (subdivisions j),closeSq 192 w p) ∨
      closeSq (6144*C) (anchor 0 j) w ∨ closeSq (6144*C) (anchor 1 j) w) :
    UnitTube R 0 j w := by
  rcases h with ⟨p,hp,hwp⟩|h|h
  · obtain ⟨n,_,hn,rfl⟩:=HyperbolicBugma.FiniteRouteList.steps_member (point j) (subdivisions j) 0 hp
    let t:=boostSample (subdivisions j) n (by have h:=subdivisions_pos j; omega) (by omega) (by omega)
    have he : point j n=fermi t (axis j) := point_direct j n (by omega)
    exact ⟨hw,t,unit_sample _ _ _,close_mono hw (fermi_future t (axis j)) (by decide) hR (by change closeSq 192 w (fermi t (axis j)); rwa [←he])⟩
  · exact ⟨hw,axis 0,unit_axis0,close_mono hw (anchor_actual 0 j).2 (by omega) hRC (close_symm h)⟩
  · exact ⟨hw,axis 1,unit_axis1,close_mono hw (anchor_actual 1 j).2 (by omega) hRC (close_symm h)⟩


theorem unit_tube_translate (i j : Nat) {R : Int} {w : Vec} (h : UnitTube R 0 j w) :
    UnitTube R i j (xTranslate i w) := by
  obtain ⟨hw,t,ht,h⟩:=h
  refine ⟨translate_future i hw,t,ht,?_⟩
  rw [←translate_fermi]
  exact (translate_close i).mpr h

theorem unit_col_clear {i j q k : Nat} {R S L K : Int}
    (hR : 0≤R) (hS : 0≤S) (hL : 0≤L) (hK0 : 0<K)
    (hKS : 2*(2*R*L)*S≤K) (hK : K<(2:Int)^k)
    (hOff : i+2*k+1≤q∨q+2*k+1≤i)
    {w z : Vec} (hw : UnitTube R i j w) (hz : HyperbolicBugma.FermiStripClearance.ColTube S q z) :
    ¬closeSq L w z := by
  obtain ⟨hwF,t,ht,hw⟩:=hw
  obtain ⟨hzF,r,hz⟩:=hz
  have htF:=fermi_future (advanceN i t) (axis j)
  have hrF:=fermi_future (axis q) r
  have hFar : farSq K (fermi (advanceN i t) (axis j)) (fermi (axis q) r) := by
    rcases hOff with h|h
    · exact fermi_far_horizontal hK0 _ _ _ _ (line_unit_to_far_axis ht hK h)
    · exact far_swap (fermi_far_horizontal hK0 _ _ _ _ (line_far_axis_to_unit ht hK h))
  intro hwz
  have h1:=close_triangle (K:=R) (L:=L) htF hwF hzF (close_symm hw) hwz
  have h2:=close_triangle (K:=2*R*L) (L:=S) htF hzF hrF h1 hz
  have hnon : 0≤2*(2*R*L)*S := Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.mul_nonneg (by omega) hL)) hS
  exact not_close_far hFar (close_mono htF hrF hnon hKS h2)

end HyperbolicBugma.FermiFarColumn

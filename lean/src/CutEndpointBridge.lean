import CutSampleData
import FieldMetric
import AnnulusArithmetic

namespace HyperbolicBugma.CutEndpointBridge
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.AddressCoefficients
open HyperbolicBugma.DistanceCoefficient HyperbolicBugma.QuadraticOrder
open HyperbolicBugma.FieldSampleApprox HyperbolicBugma.PhiInequalities HyperbolicBugma.LorentzCone
open HyperbolicBugma.FieldMetric HyperbolicBugma.SampleMargins HyperbolicBugma.RationalDisk
open HyperbolicBugma.CutSampleData

set_option maxHeartbeats 5000000

def gapNumerator : Int := angleDen/1000000

def portOrder (lock : Bool) : Fin 4→Fin 4 :=
  fun i=>if lock then i else [0,3,2,1][i.val]!

def lockRadii : Fin 4→Int
  | 0=>2958733369720556345853863431201
  | 1=>1359352943634225598198901568485
  | 2=>1515191120686009360187847435176
  | 3=>1689940746063036811578940420044

def lockStart : Fin 4→Int
  | 0=>1193933864059738918158946985915581531760993555610035399538732798586680408056639053372892633111808841140840292564223598159
  | 1=>465217498315408376780005368811301741370533389685909569170510406258659905469740711202049107302445023412234248378901137106
  | 2=>-1703324793543960437668814967741617785568430914389701756591996942017841354720384670127726346872269556614297778246148434255
  | 3=>-1703409741002168632915469544260879368515974877343874096590886694499074578287995203104741425595578108219828103657410780344

def lockEnd : Fin 4→Int
  | 0=>(1:Int)*angleDen
  | 1=>(0:Int)*angleDen
  | 2=>(-1:Int)*angleDen
  | 3=>(-2:Int)*angleDen

theorem lock_radii_interval : ∀ i : Fin 4,
    (2^100:Int)≤lockRadii i ∧ lockRadii i≤(2^102:Int) := by native_decide

def lockStartAngle (i : Fin 4) : CirclePoint :=
  let a := lockStart i
  rotateQ ((a/angleDen)%4).natAbs (firstQuadrant (a%angleDen) angleDen (by decide))

theorem lock_endpoint_circle : ∀ i : Fin 4,
    (lockStartAngle i).x=((lockDisk (portOrder true i)).x / (lockRadii (portOrder true i)-1)) ∧
    (lockStartAngle i).y=((lockDisk (portOrder true i)).y / (lockRadii (portOrder true i)-1)) := by native_decide

theorem lock_start_gaps : ∀ i : Fin 3,
    3*gapNumerator≤lockStart ⟨i.val,by omega⟩-lockStart ⟨i.val+1,by omega⟩ := by native_decide

theorem lock_wrap_gap : 3*gapNumerator≤lockStart 3+4*angleDen-lockStart 0 := by native_decide

theorem lock_end_gaps : ∀ i : Fin 3,
    3*gapNumerator≤lockEnd ⟨i.val,by omega⟩-lockEnd ⟨i.val+1,by omega⟩ := by native_decide

theorem lock_end_wrap : 3*gapNumerator≤lockEnd 3+4*angleDen-lockEnd 0 := by native_decide

theorem lock_angle_shift : ∀ i : Fin 4,
    -(4*angleDen)≤lockEnd i-lockStart i ∧
      lockEnd i-lockStart i≤4*angleDen := by native_decide

theorem lock_cut_sheet : ∀ i : Fin 4, dot (lockCut i) (lockCut i)=Phi.one ∧ (lockCut i).k.positive=true := by native_decide

theorem lock_cut_actual_close (i : Fin 4) : Future (lockCut i) ∧
    closeSq 2 (fieldSample (cayley (lockDisk i)) precision bracketQ) (lockCut i) := by
  obtain ⟨hn,hp⟩ := lock_cut_sheet i
  refine ⟨center_future hn hp,?_⟩
  unfold closeSq
  rw [hn,pmul_one,TailSeparation.dot_swap]
  exact Or.inr (lock_cut_sample_close i)
def crossRadii : Fin 4→Int
  | 0=>3441400328390432398884721120543
  | 1=>3441400328390432398884721120543
  | 2=>2347919997097319123530485535987
  | 3=>2347919997097319123530485535987

def crossStart : Fin 4→Int
  | 0=>3000833840760056836761032707640958841497444715527411606859386959296220656973443295447233484948121314065359216045138835538
  | 1=>1992960452847666742686443125158740212278154633394891721385300793017472398111554453528385701323463822291714216070706899927
  | 2=>992960452847666742686443125158740212278154633394891721385300793017472398111554453528385701323463822291714216070706899927
  | 3=>-1666292097844330304676696766231438216372902050783560177200685884072654383950151397899856369443602721242071627833692581

def crossEnd : Fin 4→Int
  | 0=>(3:Int)*angleDen
  | 1=>(2:Int)*angleDen
  | 2=>(1:Int)*angleDen
  | 3=>(0:Int)*angleDen

theorem cross_radii_interval : ∀ i : Fin 4,
    (2^100:Int)≤crossRadii i ∧ crossRadii i≤(2^102:Int) := by native_decide

def crossStartAngle (i : Fin 4) : CirclePoint :=
  let a := crossStart i
  rotateQ ((a/angleDen)%4).natAbs (firstQuadrant (a%angleDen) angleDen (by decide))

theorem cross_endpoint_circle : ∀ i : Fin 4,
    (crossStartAngle i).x=((crossDisk (portOrder false i)).x / (crossRadii (portOrder false i)-1)) ∧
    (crossStartAngle i).y=((crossDisk (portOrder false i)).y / (crossRadii (portOrder false i)-1)) := by native_decide

theorem cross_start_gaps : ∀ i : Fin 3,
    3*gapNumerator≤crossStart ⟨i.val,by omega⟩-crossStart ⟨i.val+1,by omega⟩ := by native_decide

theorem cross_wrap_gap : 3*gapNumerator≤crossStart 3+4*angleDen-crossStart 0 := by native_decide

theorem cross_end_gaps : ∀ i : Fin 3,
    3*gapNumerator≤crossEnd ⟨i.val,by omega⟩-crossEnd ⟨i.val+1,by omega⟩ := by native_decide

theorem cross_end_wrap : 3*gapNumerator≤crossEnd 3+4*angleDen-crossEnd 0 := by native_decide

theorem cross_angle_shift : ∀ i : Fin 4,
    -(4*angleDen)≤crossEnd i-crossStart i ∧
      crossEnd i-crossStart i≤4*angleDen := by native_decide

theorem cross_cut_sheet : ∀ i : Fin 4, dot (crossCut i) (crossCut i)=Phi.one ∧ (crossCut i).k.positive=true := by native_decide

theorem cross_cut_actual_close (i : Fin 4) : Future (crossCut i) ∧
    closeSq 2 (fieldSample (cayley (crossDisk i)) precision bracketQ) (crossCut i) := by
  obtain ⟨hn,hp⟩ := cross_cut_sheet i
  refine ⟨center_future hn hp,?_⟩
  unfold closeSq
  rw [hn,pmul_one,TailSeparation.dot_swap]
  exact Or.inr (cross_cut_sample_close i)

end HyperbolicBugma.CutEndpointBridge

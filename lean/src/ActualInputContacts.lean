import ActualInputSweepBase
namespace HyperbolicBugma.ActualInputStep
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.Game HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullBridge HyperbolicBugma.RestrictedEvents
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def typedContact (fs : Array Frame) (F : Frame) (e : CanonicalEvent) : GlobalContact (fullG fs).rows.size :=
  let c:=shift F e.center
  ⟨e,c,findIndex (framesVector fs) c⟩

def eraseContact {n : Nat} (t : GlobalContact n) : Contact :=
  ⟨t.e,t.globalCenter,t.cell.map Fin.val⟩

def rawContact (fs : Array Frame) (p : Fin (fullG fs).rows.size) (d h : Facing)
    (e : CanonicalEvent) : Contact :=
  let c:=baseTransform (fullG fs).rows[p.val]! d.val h.val e.center
  ⟨e,c,centerIndex (fullG fs).rows c⟩

theorem contact_eq (fs : Array Frame) (hn : (fs.toList.map Frame.c0).Nodup)
    (p : Fin (fullG fs).rows.size) (d h : Facing) (e : CanonicalEvent) :
    eraseContact (typedContact fs (base (framesVector fs)[p] d h) e)=rawContact fs p d h e := by
  simp only [typedContact,eraseContact,rawContact,findIndex_centerIndex fs hn,base_apply]

def canonicalPred (e x : CanonicalEvent) : Bool :=
  x.rankEnd==e.rank && x.rankEnd>x.rank && x.center != e.center

def typedPred {n : Nat} (t x : GlobalContact n) : Bool :=
  x.e.rankEnd==t.e.rank && x.e.rankEnd>x.e.rank && x.globalCenter != t.globalCenter

def rawPred (t x : Contact) : Bool :=
  x.e.rankEnd==t.e.rank && x.e.rankEnd>x.e.rank && x.center != t.center

theorem contact_pred_eq {n:Nat} (t x : GlobalContact n) :
    rawPred (eraseContact t) (eraseContact x)=typedPred t x := rfl

theorem canonical_typed_pred (fs : Array Frame) (F : Frame)
    (hg : gramValid F=true) (e x : CanonicalEvent) :
    typedPred (typedContact fs F e) (typedContact fs F x)=canonicalPred e x := by
  unfold typedPred typedContact canonicalPred
  have H : (shift F x.center==shift F e.center)=(x.center==e.center) := by
    by_cases he:x.center=e.center
    · simp [he]
    · have HH:shift F x.center≠shift F e.center:=fun hh=>he (HyperbolicBugma.CenteredBalls.shift_inj_frame F hg hh)
      have h1 : (shift F x.center==shift F e.center)=false := Bool.eq_false_iff.mpr (fun h => HH (beq_iff_eq.mp h))
      have h2 : (x.center==e.center)=false := Bool.eq_false_iff.mpr (fun h => he (beq_iff_eq.mp h))
      rw [h1,h2]
  simp only [bne,H]

theorem filter_map_eq {α β : Type} (f:α→β) (p:β→Bool) (xs:List α) :
    (xs.map f).filter p=(xs.filter (fun x=>p (f x))).map f := by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.filter_cons]
    split <;> simp [*,ih]

theorem typed_pred_list (fs:Array Frame) (F:Frame) (hg:gramValid F=true)
    (es:List CanonicalEvent) (e:CanonicalEvent) :
    (es.map (typedContact fs F)).filter (typedPred (typedContact fs F e))=
      (es.filter (canonicalPred e)).map (typedContact fs F) := by
  rw [filter_map_eq]
  congr 1
  exact List.filter_congr (fun x _=>canonical_typed_pred fs F hg e x)

end HyperbolicBugma.ActualInputStep

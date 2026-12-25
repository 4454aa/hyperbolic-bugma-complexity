import SafeWireGeometryCompute
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalTransport.Thin
set_option maxHeartbeats 1000000

theorem directTailFrames_eq (k : Nat) : directTailFrames k=tailFrames k := by
  induction k with
  | zero=>rfl
  | succ k ih=>unfold directTailFrames tailFrames;rw [ih];rfl

theorem directPeriodicAtlas_eq (n : Nat) : directPeriodicAtlas n=periodicAtlas n := by
  unfold directPeriodicAtlas periodicAtlas directPeriodicFrames periodicFrames
  rw [directTailFrames_eq]
  rfl

theorem directPorts_eq (T : Atlas) : directPorts T=(buildThin T).map ThinNetwork.ports := by
  unfold directPorts buildThin
  cases h : (portCenters.zip portForwards).mapM (fun (a,b)=>posesOf T a b) with
  | none=>rfl
  | some ps=>
    simp only [h,bind,Option.bind]
    by_cases hp : ps.length=32
    · simp only [hp,bne_self_eq_false,Bool.false_eq_true,if_false]
      cases hg : T.index.get? goalCells[0]! with
      | none=>rfl
      | some go=>
        cases hh : T.index.get? goalCells[1]! with
        | none=>rfl
        | some ht=>rfl
    · simp [hp]

theorem directStep_eq (A : Atlas) (gi u d : Nat) :
    directSafeStep A gi u d=geometrySafeStep A gi u d := by
  unfold directSafeStep geometrySafeStep
  rw [quick_fast_eq A (u/4) (u%4) d (by omega)]

theorem directRun_eq (A : Atlas) (gi u : Nat) (ds : List Nat) :
    directWordRun A gi u ds=geometryWordRun A gi u ds := by
  induction ds generalizing u with
  | nil=>rfl
  | cons d ds ih=>
    simp only [directWordRun,geometryWordRun,directStep_eq]
    cases h : geometrySafeStep A gi u d <;> simp [h,Option.bind,ih]

theorem directCheck_eq (A : Atlas) (P : Array Nat) (c : SafeWireWord) :
    directWordCheck A P c=geometryWordCheck A P c := by
  unfold directWordCheck geometryWordCheck
  cases h : ownerGroup c.src with
  | none=>simp [h]
  | some gi=>simp [h,directRun_eq]

theorem directWireCertificate_eq : directWireCertificateChecked=safeWireGeometryCheck := by
  unfold directWireCertificateChecked safeWireGeometryCheck
  dsimp only
  rw [directPeriodicAtlas_eq,directPorts_eq]
  cases h : buildThin (periodicAtlas 4) with
  | none=>simp [h]
  | some T=>
    simp only [h,Option.map_some]
    apply congrArg (fun f=>safeWireWords.all f)
    funext c
    exact directCheck_eq _ _ c
end HyperbolicBugma.GlobalTransport

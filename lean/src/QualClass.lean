import QualGroupSound
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.GlobalTransport.Thin HyperbolicBugma.FastDistances HyperbolicBugma.Periodic
set_option maxHeartbeats 2000000

theorem qual_diag_eq (u:Nat) (ds:List Nat) :
    ds.all (pointsDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u)=
      directionClassAt (directPeriodicAtlas 4) parkedCells u ds := by
  simp only [show pointsDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u=
    hashedDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u from funext (points_direction_class_eq _ u)]
  simp only [show hashedDirectionClass (directPeriodicAtlas 4) (parkIndex parkedCells) u=
    quickDirectionClass (directPeriodicAtlas 4) parkedCells u from funext (hashedDirectionClass_eq _ _ _)]
  unfold directionClassAt
  exact congrArg (List.all ds) (funext (quickDirectionClass_eq parkedCells u))

theorem qual_extended_eq (gi u:Nat) (ds:List Nat) :
    (quickExtendedQueries (directPeriodicAtlas 4) u ds).all (fastWordAllowed gi)=
      (extendedQueries (directPeriodicAtlas 4) u ds).all (extendedAllowed gi) := by
  rw [quickExtendedQueries_eq,show fastWordAllowed gi=wordAllowed gi from funext (fast_word_allowed_eq gi)]
  rfl

theorem qual_first_class {T:Network} (hT:periodicReference=some T) (hQ:QualAll)
    {kind:WindowKind} {gi root:Nat} (hr:root<64)
    (hg:ownerGroup root=some gi) (hcl:gi∈repClass kind) :
    directionClassAt T.atlas parkedCells T.ports[root]! [if root%2=0 then 2 else 0]=true ∧
    ∀ x∈extendedQueries T.atlas T.ports[root]! [if root%2=0 then 2 else 0],kind.query x := by
  obtain ⟨N,rfl,hA,_,H⟩:=qual_ref hT hQ hr hg (FastDistances.Walk.nil (special T))
  unfold qualRoot at H
  simp only [Bool.and_eq_true] at H
  constructor
  · change directionClassAt N.atlas parkedCells N.ports[root]! _=true
    rw [hA,←qual_diag_eq,←hA]
    exact H.2
  · intro x hx
    apply extended_allowed_query hcl
    have HE:=H.1.2
    rw [hA,qual_extended_eq,←hA] at HE
    exact List.all_eq_true.mp HE x hx

theorem qual_ordinary_class {T:Network} (hT:periodicReference=some T) (hQ:QualAll)
    {kind:WindowKind} {gi root u k:Nat} (hr:root<64)
    (hg:ownerGroup root=some gi) (hcl:gi∈repClass kind)
    (w:FastDistances.Walk (next T root) (special T) u k)
    (hu:u<special T) (hc:T.cut[u/4]!.isSome=false) :
    directionClassAt T.atlas parkedCells u [0,1,2,3]=true ∧
      ∀ x∈extendedQueries T.atlas u [0,1,2,3],kind.query x := by
  obtain ⟨N,rfl,hA,H,_⟩:=qual_ref hT hQ hr hg w
  unfold qualOrdinary at H
  change u<sp N at hu
  change N.cut[u/4]!.isSome=false at hc
  simp only [show ¬u≥sp N by omega,decide_false,hc,Bool.false_or,Bool.false_eq_true,if_false,Bool.and_eq_true] at H
  constructor
  · change directionClassAt N.atlas parkedCells u _=true
    rw [hA,←qual_diag_eq,←hA]
    exact H.2.2
  · intro x hx
    apply extended_allowed_query hcl
    have HE:=H.2.1.2
    rw [hA,qual_extended_eq,←hA] at HE
    exact List.all_eq_true.mp HE x hx
end HyperbolicBugma.GlobalTransport

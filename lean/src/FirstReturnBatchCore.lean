import FirstReturnCore
namespace HyperbolicBugma.FirstReturn
open HyperbolicBugma.Game HyperbolicBugma.LockCheck

def auditSeedB (g : Geometry) (r : Seed) : Bool :=
  match auditSeed g r false, auditSeed g r true with
  | .ok true,.ok true=>true
  | _,_=>false

def auditBatch (i : Nat) : Bool :=
  match parseSweeps sweepText with
  | none=>false
  | some table=>((seeds.drop (8*i)).take 8).all (auditSeedB (geometry table))

def cleanBatch (i : Nat) : Bool :=
  match parseSweeps sweepText with
  | none=>false
  | some table=>((clean.drop (4*i)).take 4).all (checkClean (geometry table))

-- The list equalities check only the fixed input data, not transitions.
theorem seeds_partition :
    ((List.range 8).flatMap (fun i=>(seeds.drop (8*i)).take 8))=seeds := by native_decide
theorem clean_partition :
    ((List.range 4).flatMap (fun i=>(clean.drop (4*i)).take 4))=clean := by native_decide

theorem all_flatMap_eq {A B : Type} (xs : List A) (f : A→List B) (p : B→Bool) :
    (xs.flatMap f).all p=xs.all (fun x=>(f x).all p) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [List.flatMap_cons,List.all_append,ih]

theorem combine_audit (h : (List.range 8).all auditBatch=true) : audit=true := by
  unfold audit auditBatch at *
  cases he : parseSweeps sweepText with
  | none=>simp [he] at h;have hh:=h 0;omega
  | some table=>
    simp only [he]
    change seeds.all (auditSeedB (geometry table))=true
    rw [←seeds_partition,all_flatMap_eq]
    simpa [he] using h

theorem combine_clean (h : (List.range 4).all cleanBatch=true) : cleanAudit=true := by
  unfold cleanAudit cleanBatch at *
  cases he : parseSweeps sweepText with
  | none=>simp [he] at h;have hh:=h 0;omega
  | some table=>
    simp only [he]
    rw [←clean_partition,all_flatMap_eq]
    simpa [he] using h
end HyperbolicBugma.FirstReturn

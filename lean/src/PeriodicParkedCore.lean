import LockPlacement
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.GramInverse
def compactParked : List Vec := (parkedCells.take 22).map (shift (invFrame lockPlacement[0]!))

def parkedAt (l b : Nat) : List Vec := compactParked.map (shift (lockFrame l b))

def parkedN (n : Nat) : List Vec :=
  (List.range (2*n)).flatMap fun i=>parkedAt (i/2) (i%2)

theorem parked_reference : parkedN 4=parkedCells := by native_decide

theorem parked_nodup : compactParked.Nodup ∧ compactParked.length=22 := by native_decide

theorem parkedN_members {n : Nat} {x : Vec} : x∈parkedN n ↔ ∃ l<n,∃ b<2,x∈parkedAt l b := by
  unfold parkedN
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hx⟩
    have h:=List.mem_range.mp hi
    exact ⟨i/2,by omega,i%2,by omega,hx⟩
  · rintro ⟨l,hl,b,hb,hx⟩
    refine ⟨2*l+b,List.mem_range.mpr (by omega),?_⟩
    rwa [show (2*l+b)/2=l by omega,show (2*l+b)%2=b by omega]

theorem parked_length (n : Nat) : (parkedN n).length=44*n := by
  unfold parkedN
  have h : ∀ (xs : List Nat), (xs.flatMap (fun i=>parkedAt (i/2) (i%2))).length=22*xs.length := by
    intro xs
    induction xs with
    | nil=>rfl
    | cons i xs ih=>
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [parkedAt,List.length_map,parked_nodup.2,List.length_cons]
      omega
  rw [h,List.length_range]
  omega

end HyperbolicBugma.GlobalTransport

import DecimalKey
import BaseAlgebra
import FullSearch
import AddressBitBound

/-! The PSPACE decision procedure starts from the source level's explicit
exact centre addresses, canonical headings and floors. No move word is
given to the algorithm; words appear only in the validity specification. -/
namespace HyperbolicBugma.InputResolve
set_option maxHeartbeats 50000
open HyperbolicBugma
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.CoefficientBound
open HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey
open HyperbolicBugma.FullState HyperbolicBugma.FullRules HyperbolicBugma.FullGeometry HyperbolicBugma.FullSearch
open HyperbolicBugma.BaseAlgebra HyperbolicBugma.AddressCoefficients HyperbolicBugma.AddressBitBound

structure LevelInput (n : Nat) where
  centers : Vector Vec n
  floors : Vector (Option (Fin 7)) n
  start : FullState.State n

def legalCenters {n : Nat} (cs : Vector Vec n) : Prop :=
  ∀ i : Fin n, ∃ ds : List (Fin 4), cs[i]=(follow origin ds).c0

def prepare {n : Nat} (cs : Vector Vec n) : Vector Frame n :=
  Vector.ofFn (fun i => (canonicalResolve decimalKey cs[i]).getD origin)

def floorOf {n : Nat} (I : LevelInput n) (q : Fin n) : Option (Fin 7) := I.floors[q]

def solveInput {n : Nat} (I : LevelInput n) : Bool :=
  checkWin (build (prepare I.centers) (floorOf I)) I.start

def sourceFrames {n : Nat} (cs : Vector Vec n) (fs : Vector Frame n) : Prop :=
  ∀ i : Fin n, ∃ ds : List (Fin 4), cs[i]=(follow origin ds).c0 ∧
    fs[i]=canonicalNormalize decimalKey (follow origin ds)

def sourceWinnable {n : Nat} (I : LevelInput n) : Prop :=
  ∃ fs : Vector Frame n, sourceFrames I.centers fs ∧
    winnable (build fs (floorOf I)) I.start

theorem prepared_entry {n : Nat} (cs : Vector Vec n) (i : Fin n)
    (ds : List (Fin 4)) (h : cs[i]=(follow origin ds).c0) :
    (prepare cs)[i]=canonicalNormalize decimalKey (follow origin ds) := by
  have h0 : (prepare cs)[i]=(canonicalResolve decimalKey cs[i]).getD origin := by
    unfold prepare
    exact Vector.getElem_ofFn i.isLt
  have h1 : canonicalResolve decimalKey cs[i]=some (canonicalNormalize decimalKey (follow origin ds)) := by
    exact (congrArg (canonicalResolve decimalKey) h).trans (actual_canonical_resolve ds)
  rw [h0,h1]
  rfl

theorem prepare_source {n : Nat} (cs : Vector Vec n) (h : legalCenters cs) :
    sourceFrames cs (prepare cs) := by
  intro i
  obtain ⟨ds,hd⟩ := h i
  exact ⟨ds,hd,prepared_entry cs i ds hd⟩

theorem source_unique {n : Nat} (cs : Vector Vec n) (fs : Vector Frame n)
    (h : sourceFrames cs fs) : prepare cs=fs := by
  apply Vector.ext
  intro i hi
  let q : Fin n := ⟨i,hi⟩
  obtain ⟨ds,hd,hf⟩ := h q
  exact (prepared_entry cs q ds hd).trans hf.symm


end HyperbolicBugma.InputResolve

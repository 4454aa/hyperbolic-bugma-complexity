import InputResolve
import InputRay
import GeometryProfile
import WorkspaceCount
import MeasuredSearch
import FollowEquiv

/-! A uniform deterministic polynomial-space certificate for the exact
address-level decision algorithm. This theorem exposes both correctness
and all relevant finite-data budgets; the conventional binary machine
implementation uses sequential counters, fixed-width records, and the
schoolbook arithmetic primitives. It does not assert a formal Lean-to-JS
compiler or a Turing-machine simulation of the implementation. -/
namespace HyperbolicBugma.UpperProfile
open HyperbolicBugma
open HyperbolicBugma.Physical HyperbolicBugma.RoomSweep HyperbolicBugma.CoefficientBound
open HyperbolicBugma.FullState HyperbolicBugma.FullRules HyperbolicBugma.FullGeometry HyperbolicBugma.FullSearch
open HyperbolicBugma.InputResolve HyperbolicBugma.GeometryProfile HyperbolicBugma.WorkspaceCount
open HyperbolicBugma.AlgebraPayload HyperbolicBugma.SweepPayload HyperbolicBugma.RadicalPayload
open HyperbolicBugma.FollowScratch HyperbolicBugma.FollowEquiv HyperbolicBugma.MeasuredSearch
open HyperbolicBugma.AddressCoefficients HyperbolicBugma.AddressBitBound
open HyperbolicBugma.SpaceBound

structure UpperCertificate {n : Nat} (I : LevelInput n) (B : Nat) : Prop where
  correct : solveInput I=true ↔ sourceWinnable I
  addressCounter : ∀ i : Fin n, 2*tangentBudget (pn I.centers[i].k)+1≤2^(4*B+17)
  frameBound : ∀ i : Fin n, fn (prepare I.centers)[i]≤2^(4*B+17)
  baseBound : ∀ (p : Fin n) (d h : Facing),
    fn (base (prepare I.centers)[p] d h)≤2^(4*B+20)
  completeRay : ∀ (m : Nat) (p : Fin n) (h : Facing),
    rayAux (build (prepare I.centers) (floorOf I)) (n+m) p h=
      ray (build (prepare I.centers) (floorOf I)) p h
  completeSweep : ∀ (p : Fin n) (d h : Facing) (k : Nat),
    (workOf (prepare I.centers) (base (prepare I.centers)[p] d h) k).queue=[]
  sweepCount : ∀ (p : Fin n) (d h : Facing) (k : Nat),
    (exactSweep (prepare I.centers) p d h k).length≤eventCap n
  sweepPayload : ∀ (p : Fin n) (d h : Facing) (k : Nat), k≤n →
    Payload k (2^(frameBits n)) (workOf (prepare I.centers) (base (prepare I.centers)[p] d h) k)
  workCounts : ∀ (p : Fin n) (d h : Facing) (k : Nat),
    let w := workOf (prepare I.centers) (base (prepare I.centers)[p] d h) k
    w.queue.length≤1+4*commonFuel n ∧ w.seen.length≤commonFuel n ∧ w.items.length≤eventCap n
  rootPayload : ∀ (p : Fin n) (d h : Facing) (k : Nat), k≤n →
    ∀ x∈(workOf (prepare I.centers) (base (prepare I.centers)[p] d h) k).items,
    rootBound (2^(rootBits n)) x.2.1 ∧ rootBound (2^(rootBits n)) x.2.2
  shiftedPayload : ∀ (p : Fin n) (d h : Facing) (k : Nat), k≤n →
    ∀ x∈(workOf (prepare I.centers) (base (prepare I.centers)[p] d h) k).items,
    vn (shift (base (prepare I.centers)[p] d h) x.1)≤2^(4*B+20+frameBits n+1)
  movedPayload : ∀ (s t : State n) (a b : Fin n) (d h : Facing) (k : Nat) (ms : List (Fin n)),
    sweepApply (build (prepare I.centers) (floorOf I)) s a b
      (exactSweep (prepare I.centers) a d h k)=some (t,ms) →
    ms.length≤pushCap n
  followPayload : ∀ (stack : List (HeartEntry n)) (targets : List (Fin n×Facing))
    (p : Fin n) (port h d : Facing) (s : State n), stack.length≤n →
    (followChain (build (prepare I.centers) (floorOf I)) stack targets p port h d s).displaced.length≤n*pushCap n
  actualFollowLoop : ∀ (stack : List (HeartEntry n)) (targets : List (Fin n×Facing))
    (p : Fin n) (port h d : Facing) (s : State n),
    oldFollow (build (prepare I.centers) (floorOf I)) stack targets p port h d s =
    some (followChain (build (prepare I.centers) (floorOf I)) stack targets p port h d s).state
  actualTransition : ∀ (s : State n) (d : Facing),
    transition (build (prepare I.centers) (floorOf I)) s d=
    transitionFactored (build (prepare I.centers) (floorOf I)) s d
  actualSearch : (winMeasured (build (prepare I.centers) (floorOf I)) I.start).1=solveInput I
  stackBound : (winMeasured (build (prepare I.centers) (floorOf I)) I.start).2≤bits n+2
  workspaceBound : workspace n B≤100000000000000000000000*(n+B+1)^5

theorem actual_pspace_upper_certificate {n : Nat} (I : LevelInput n) (B : Nat)
    (hv : legalCenters I.centers) (hb : inputBits I B) : UpperCertificate I B := by
  let fs := prepare I.centers
  let g := build fs (floorOf I)
  have hg : ∀ i : Fin n, gramValid fs[i]=true := fun i=>(prepared_good I.centers hv i).1
  have hgb : SweepBounded g := exact_bounded fs (floorOf I)
  refine ⟨solveInput_correct I hv,?_,prepared_coeff_bits I B hv hb,
    prepared_base_bits I B hv hb,prepared_ray_correct I hv,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,workspace_polynomial n B⟩
  · intro i
    have hi : pn I.centers[i].k≤2^B := Nat.le_trans (show pn I.centers[i].k≤vn I.centers[i] by unfold vn; omega) (hb i)
    exact enumeration_counter_exp hi
  · exact fun p d h k => source_time_contact_complete fs hg p d h k
  · exact fun p d h k => HyperbolicBugma.EdgeScratchSharp.exactSweep_bound_sharp fs p d h k
  · exact fun p d h k hk => work_payload fs (base fs[p] d h) k hk
  · exact fun p d h k => work_counts fs (base fs[p] d h) k
  · exact fun p d h k hk x hx => work_roots fs (base fs[p] d h) k hk x hx
  · exact fun p d h k hk x hx =>
      global_contact_bits fs (base fs[p] d h) k hk (prepared_base_bits I B hv hb p d h) x hx
  · intro s t a b d h k ms hm
    exact HyperbolicBugma.EdgeScratchSharp.exactSweep_moved_bound_sharp fs (floorOf I) s t a b d h k ms hm
  · exact fun stack targets p port h d s hs => chain_displaced_bound g hgb stack targets p port h d s hs
  · exact fun stack targets p port h d s=>oldFollow_eq g stack targets p port h d s
  · exact fun s d=>transitionFactored_eq g s d
  · exact winMeasured_value g I.start
  · exact winMeasured_depth g I.start

end HyperbolicBugma.UpperProfile

import PackedGridPlan
import NativePrefixFrames
import HaloFrameAtlas
import FermiQueryFamily
import PriorityAtlas
namespace HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.AllCenters HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone
open HyperbolicBugma.ComputedEdges HyperbolicBugma.ActualArmTransport HyperbolicBugma.CoefficientBound
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.GridDirectedEdges HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.ActualCenterRoute
open HyperbolicBugma.FermiBoost HyperbolicBugma.FermiAxisNearest
set_option maxRecDepth 10000
set_option maxHeartbeats 0

-- Fixed finite local templates may use this chooser; no local search
-- depending on the input strip length is needed.
noncomputable def centerFrame (v : Vec) : Frame := by
  classical
  exact if h : Future v ∧ dot v v=Phi.one then Classical.choose (frame_exists h.1 h.2) else origin

theorem center_frame_spec {v : Vec} (h : Future v ∧ dot v v=Phi.one) :
    frameValid (centerFrame v) ∧ (centerFrame v).c0=v := by
  unfold centerFrame
  rw [dif_pos h]
  exact Classical.choose_spec (frame_exists h.1 h.2)

noncomputable def widen (vs : List Vec) : List Frame :=
   vs.flatMap (fun v=>haloFrames (centerFrame v))

theorem widen_valid {vs : List Vec}
    (hv : ∀ v∈vs, Future v ∧ dot v v=Phi.one) (F : Frame) (hm : F∈widen vs) :
    frameValid F := by
  obtain ⟨v,hm,hh⟩:=List.mem_flatMap.mp hm
  exact halo_frame_valid (center_frame_spec (hv v hm)).1 hh

theorem widen_near {vs : List Vec}
    (hv : ∀ v∈vs, Future v ∧ dot v v=Phi.one) {F : Frame} (hm : F∈widen vs) :
    ∃ v∈vs,∃ n≤3,Walk v F.c0 n := by
  obtain ⟨v,hm,hh⟩:=List.mem_flatMap.mp hm
  have hF:=center_frame_spec (hv v hm)
  obtain ⟨n,hn,hw⟩:=halo_walk hF.1 hh
  rw [hF.2] at hw
  exact ⟨v,hm,n,hn,hw⟩

def unique {α : Type} [DecidableEq α] : List α→List α
  | []=>[]
  | x::xs=>if x∈xs then unique xs else x::unique xs

theorem unique_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x∈unique xs ↔ x∈xs := by
  induction xs with
  | nil=>simp [unique]
  | cons y ys ih=>
    unfold unique
    split <;> simp_all [List.mem_cons]

theorem unique_nodup {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil=>simp [unique]
  | cons x xs ih=>
    unfold unique
    split
    · exact ih
    · simp_all [unique_mem]

def sites {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :=
    unique (allSites hI B)

def nativeLocal (role : SiteRole) : List Frame :=
  match role with | .lock=>nativeFrames true | .cross=>nativeFrames false | .plain=>[]

def prefixLocal (role : SiteRole) : List Frame :=
  match role with
  | .lock=>(List.finRange 4).flatMap (allPrefixFrames true)
  | .cross=>(List.finRange 4).flatMap (allPrefixFrames false)
  | .plain=>[]

noncomputable def armLocal {S : GridScale} (G : GridFamily S) (p : Point)
    (role : SiteRole) (ds : List (Fin 4)) : List Frame :=
  match role with
  | .lock=>widen ((List.finRange 4).flatMap ((G.device p.2 true).arms))
  | .cross=>widen ((List.finRange 4).flatMap ((G.device p.2 false).arms))
  | .plain=>widen (ds.flatMap (emptySpoke (G.horiz p.2)))

def install (S : GridScale) (p : Point) (fs : List Frame) : List Frame :=
  fs.map (compose (macroFrame p.1 (S.row p.2)))

def nativeBase (S : GridScale) {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :=
  (sites hI B).flatMap fun p=>install S p (nativeLocal (siteRole hI B p))

def prefixExtras (S : GridScale) {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w) :=
  (sites hI B).map fun p=>install S p (prefixLocal (siteRole hI B p))

noncomputable def armExtras {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) :=
  (sites hI B).map fun p=>install S p (armLocal G p (siteRole hI B p) (activeSides hI B p))

noncomputable def edgeLocal {S : GridScale} (G : GridFamily S) (p q : Point) : List Frame :=
  if q.1=p.1+1 then (widen ((G.horiz p.2).cells)).map (compose (eastFrame p.1))
  else if q.2=p.2+1 then (widen (verticalCells G (0,p.2))).map (compose (eastFrame p.1))
  else if p.1=q.1+1 then (widen ((G.horiz q.2).cells)).map (compose (eastFrame q.1))
  else (widen (verticalCells G (0,q.2))).map (compose (eastFrame q.1))

noncomputable def edgeExtras {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) :=
  (allEdges hI B).map fun e=>edgeLocal G e.src e.dst

noncomputable def packedAtlas {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) : Array Frame :=
  priorityAtlas (nativeBase S hI B) (prefixExtras S hI B ++ armExtras G hI B ++ edgeExtras G hI B)

end HyperbolicBugma.ActualPackedAtlas

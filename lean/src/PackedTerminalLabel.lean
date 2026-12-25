import PackedTagGeometry
import PackedCutLabels
namespace HyperbolicBugma.PackedTerminalLabel
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.StripStockCore HyperbolicBugma.StripRoutes
open HyperbolicBugma.PackedTagGeometry HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedCutLabels HyperbolicBugma.FramePorts
open HyperbolicBugma.FermiGridSeparation HyperbolicBugma.CutArmRay
set_option maxHeartbeats 300000
set_option maxRecDepth 10000

attribute [local irreducible] packedAtlas

theorem find_flat_unique {A C : Type} [DecidableEq A] (xs:List A) (f:A→List C)
    (p:C→Bool) {a:A} {b:C} (ha:a∈xs) (hb:(f a).find? p=some b)
    (H:∀ x∈xs,x≠a→(f x).find? p=none) :
    (xs.flatMap f).find? p=some b := by
  induction xs with
  | nil=>simp at ha
  | cons x xs ih=>
    rw [List.flatMap_cons,List.find?_append]
    by_cases he:x=a
    · subst x; simp [hb]
    · have hm:a∈xs:=(List.mem_cons.mp ha).resolve_left (Ne.symm he)
      rw [H x (by simp) he,ih hm (fun y hy=>H y (by simp [hy]))]
      rfl

theorem terminal_neighbor_injective : ∀ d e:Fin 4,
    (nextFrame origin d.val).c0=(nextFrame origin e.val).c0→d=e:=by native_decide

def terminalTags {I:Instance} {w:Nat} (S:GridScale) (B:Bandwidth I w) (p:Point) (d:Fin 4) :=
    tagFrames (chartFrame S p) [nextFrame origin d.val] ((socketAt B p d).map (loc B))

theorem terminal_find {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:Socket} (hs:s.valid I) :
    let p:=socketSite B s
    let d:=cutSector true (localSide s)
    let v:=(chartFrame S p (nextFrame origin d.val)).c0
    ((List.finRange 4).flatMap (terminalTags S B p)).find? (fun r=>r.1==v)=some (v,loc B s) := by
  dsimp only
  let p:=socketSite B s
  let d:=cutSector true (localSide s)
  let v:=(chartFrame S p (nextFrame origin d.val)).c0
  have hh:=socketAt_complete hI B hs
  apply find_flat_unique _ _ _ (a:=d) ((by decide : ∀ d:Fin 4,d∈List.finRange 4) d)
  · simp [terminalTags,p,d,hh,tagFrames,v]
  · intro i hi hid
    apply List.find?_eq_none.mpr
    intro r hr hm
    obtain ⟨_,F,hF,hFV⟩:=tagFrames_mem hr
    simp only [List.mem_singleton] at hF
    subst F
    have he:(chartFrame S p (nextFrame origin i.val)).c0=v:=hFV.trans (beq_iff_eq.mp hm)
    exact hid (terminal_neighbor_injective i d ((queryChart S p).inj _ _ he))

theorem plain_terminal_find {S:GridScale} (G:GridFamily S)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:Socket} (hs:s.valid I) :
    let p:=socketSite B s
    let d:=cutSector true (localSide s)
    let v:=(chartFrame S p (nextFrame origin d.val)).c0
    (plainTags G hI B p).find? (fun r=>r.1==v)=some (v,loc B s) := by
  dsimp only
  unfold plainTags
  rw [List.find?_append]
  change (((List.finRange 4).flatMap (terminalTags S B (socketSite B s))).find? _).or _=_
  rw [terminal_find hI B hs]
  rfl

end HyperbolicBugma.PackedTerminalLabel

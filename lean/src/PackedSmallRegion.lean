import PackedSiteBox
namespace HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.RoomTransport
open HyperbolicBugma.RoomSweep HyperbolicBugma.GramInverse HyperbolicBugma.FramePorts
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.LorentzCone HyperbolicBugma.FieldMetric
open HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.NativePrefixFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.PackedGridPlan HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.FermiMacroFrames HyperbolicBugma.FermiVerticalRoute
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.MacroWireRoute
open HyperbolicBugma.FermiStrip HyperbolicBugma.ActualArmTransport HyperbolicBugma.SampleMargins
open HyperbolicBugma.QuadraticOrder HyperbolicBugma.ActualRoomSeparation
open HyperbolicBugma.OldPrefixRadiusBound HyperbolicBugma.PhiInequalities
open HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiDeviceTemplates
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.ComputedEdges
open HyperbolicBugma.CompleteCutArms HyperbolicBugma.GuardGeometry
open HyperbolicBugma.ProtectedQueryCoverage HyperbolicBugma.FermiQueryFamily HyperbolicBugma.WideHaloSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiStripClearance HyperbolicBugma.FermiHorizontalAttachSplit
open HyperbolicBugma.FermiTemplateWindow (xTranslate)
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

theorem small_box {S : GridScale} {p : Point} {q : Vec} (hq : Future q ∧ closeSq (2^77) unitK q) :
    BoxTube S p.1 p.2 (shift (macroFrame p.1 (S.row p.2)) q) := by
  obtain ⟨hf,hb⟩:=hq
  have hT:=macro_valid p.1 (S.row p.2)
  have hP : (2^77:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  refine ⟨shift_future _ hT.1 hT.2.2 hf,?_⟩
  have hh:=(shift_close (macroFrame p.1 (S.row p.2)) hT.1 unitK q _).mpr
    (close_mono unitK_future hf (by decide) hP hb)
  rw [shift_unit_center,macro_center] at hh
  exact hh

theorem query_anchor_near {S : GridScale} {p : Point} {q : Vec} (hq : Future q ∧ closeSq (2^77) unitK q) :
    closeSq (2^77) (anchor p.1 (S.row p.2)) (shift (macroFrame p.1 (S.row p.2)) q) := by
  have ht:=macro_valid p.1 (S.row p.2)
  have hh:=(shift_close (macroFrame p.1 (S.row p.2)) ht.1 unitK q _).mpr hq.2
  rw [shift_unit_center,macro_center] at hh
  exact hh

theorem exterior_clear {S : GridScale} {p : Point} {q v : Vec} (hq : Future q ∧ closeSq (2^77) unitK q)
    (hv : Future v) (hFar : ¬closeSq ((2^29)*S.R) (anchor p.1 (S.row p.2)) v) :
    ¬closeSq (4^5) (shift (macroFrame p.1 (S.row p.2)) q) v := by
  intro h
  have hqf:=(small_box (S:=S) (p:=p) hq).1
  have hh:=close_triangle (anchor_actual p.1 (S.row p.2)).2 hqf hv (query_anchor_near hq) h
  have he : 2*(2^77:Int)*(4^5)≤(2^29)*S.R:=by have :=S.hT; have :=S.hRT; omega
  exact hFar (close_mono (anchor_actual p.1 (S.row p.2)).2 hv (by decide) he hh)

theorem horiz_query_clear {S : GridScale} {j i : Nat} (H : HorizontalTemplate S j)
    {p : Point} {q v : Vec} (hq : Future q ∧ closeSq (2^77) unitK q) (hv : v∈H.cells) :
    ¬closeSq (4^5) (shift (macroFrame p.1 (S.row p.2)) q) (xTranslate i v) := by
  have hF:=(H.cellActual v hv).1
  have hE:=east_frame_valid i
  have hvf:Future (xTranslate i v):=by rw [←east_frame_action_all]; exact shift_future _ hE.1 hE.2.2 hF
  have hqf:=(small_box (S:=S) (p:=p) hq).1
  by_cases hp:p.2=j∧(p.1=i∨p.1=i+1)
  · obtain ⟨hr,hc⟩:=hp
    rcases p with ⟨a,b⟩
    change b=j at hr; subst b
    rcases hc with he|he
    · change a=i at he; subst a
      apply exterior_clear (p:=(_,j)) hq hvf
      intro h
      rw [anchor_translate i (S.row j),←east_frame_action_all,←east_frame_action_all] at h
      exact (H.cellExterior v hv).1 ((shift_close _ hE.1 _ _ _).mp h)
    · change a=i+1 at he; subst a
      apply exterior_clear (p:=(_,j)) hq hvf
      intro h
      exact (H.cellExterior v hv).2 (by
        have he : anchor (i+1) (S.row j)=xTranslate i (anchor 1 (S.row j)):=by
          exact anchor_translate_add i 1 (S.row j)
        rw [he,←east_frame_action_all,←east_frame_action_all] at h
        exact (shift_close _ hE.1 _ _ _).mp h)
  · have hh:=horizontal_box_clear (H:=H) (i:=i) (q:=p.1) (r:=p.2)
        (by omega : j≠p.2∨(p.1≠i∧p.1≠i+1)) hv (small_box (S:=S) (p:=p) hq)
    intro h
    exact hh (close_mono hvf hqf (by decide) (by decide : (4:Int)^5≤4^9) (close_symm h))

theorem shift_walk (F : Frame) (hF : frameValid F) {u v : Vec} {n : Nat} (h : Walk u v n) :
    Walk (shift F u) (shift F v) n := by
  induction h with
  | nil hu=>exact Walk.nil (shift_future F hF.1 hF.2.2 hu)
  | cons he r ih=>exact Walk.cons (shift_edge F hF.1 hF.2.2 he) ih

theorem widened_horizontal_query {S : GridScale} {j i : Nat} (H : HorizontalTemplate S j)
    {p : Point} {q : Vec} (hq : Future q ∧ closeSq (2^77) unitK q)
    {F : Frame} (hF : F∈(widen H.cells).map (compose (eastFrame i))) :
    shift (macroFrame p.1 (S.row p.2)) q≠F.c0 := by
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hF
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near H.cellActual hd
  have hg:=horiz_query_clear H (i:=i) (p:=p) hq hv
  have ht:=shift_walk (eastFrame i) (east_frame_valid i) hw
  change shift (macroFrame p.1 (S.row p.2)) q≠shift (eastFrame i) D.c0
  rw [←east_frame_action_all] at hg
  exact no_query_open hg ht (by omega)


theorem vertical_card_far (S : GridScale) {n : Nat} (hn : S.V≤n) (d : Fin 4) :
    ¬closeSq ((2^29)*S.R) unitK (shift (cardFrame d) (eastCenter n)) := by
  intro h
  have hh:=(shift_close (cardFrame d) (card_frame_valid d).1 unitK (eastCenter n) ((2^29)*S.R))
  have h0 : ∀ d : Fin 4, shift (cardFrame d) unitK=unitK:=by native_decide
  rw [h0 d] at hh
  have hv:=hh.mp h
  have hA : 0<(2^29:Int)*S.R:=by have :=S.hT; have :=S.hRT; omega
  have hlt:=ray_index_order hA hv S.vFar
  omega

theorem vertical_incident_far {S : GridScale} {i a b : Nat} (hd : a+S.V≤b∨b+S.V≤a) :
    ¬closeSq ((2^29)*S.R) (anchor i a) (anchor i b) := by
  rcases hd with h|h
  · let n:=b-a
    have hn:S.V≤n:=by dsimp [n]; omega
    have he:a+n=b:=by dsimp [n]; omega
    intro hh
    have hF:=macro_valid i a
    have ht:=(shift_close (macroFrame i a) hF.1 unitK (shift (cardFrame 1) (eastCenter n)) ((2^29)*S.R))
    rw [shift_unit_center,macro_center,macro_south_ray,he] at ht
    exact vertical_card_far S hn 1 (ht.mp hh)
  · let n:=a-b
    have hn:S.V≤n:=by dsimp [n]; omega
    have he:b+n=a:=by dsimp [n]; omega
    intro hh
    have hF:=macro_valid i a
    have hc:shift (macroFrame i a) (shift (cardFrame 3) (eastCenter n))=anchor i b:=by
      rw [←he]; exact macro_north_ray i b n
    have ht:=(shift_close (macroFrame i a) hF.1 unitK (shift (cardFrame 3) (eastCenter n)) ((2^29)*S.R))
    rw [shift_unit_center,macro_center,hc] at ht
    exact vertical_card_far S hn 3 (ht.mp hh)

theorem vertical_query_clear {S : GridScale} (G : GridFamily S) (i j : Nat)
    {p : Point} {q v : Vec} (hq : Future q ∧ closeSq (2^77) unitK q) (hv : v∈verticalCells G (0,j)) :
    ¬closeSq (4^5) (shift (macroFrame p.1 (S.row p.2)) q) (xTranslate i v) := by
  obtain ⟨r,hr,hrb,rfl⟩:=vertical_member _ _ _ hv
  change S.row j+S.V≤r at hr
  change r≤S.row j+S.V+(S.step-2*S.V) at hrb
  rw [←anchor_translate i r]
  have hvf:=(anchor_actual i r).2
  have hqf:=(small_box (S:=S) (p:=p) hq).1
  have hs:=S.stepV
  have hrb':r+S.V≤S.row (j+1):=by rw [S.row_succ]; omega
  have hr':S.row j+S.V≤r:=hr
  have hbase : S.base≤r:=by unfold GridScale.row at hr; omega
  by_cases hp:p.1=i∧(p.2=j∨p.2=j+1)
  · rcases p with ⟨a,b⟩
    obtain ⟨ha,hb⟩:=hp
    change a=i at ha; subst a
    rcases hb with hb|hb
    · change b=j at hb; subst b
      exact exterior_clear (p:=(i,j)) hq hvf (vertical_incident_far (Or.inl hr'))
    · change b=j+1 at hb; subst b
      exact exterior_clear (p:=(i,j+1)) hq hvf (vertical_incident_far (Or.inr hrb'))
  · have hd : i≠p.1∨r+2*S.k≤S.row p.2∨S.row p.2+2*S.k≤r := by
      by_cases he:i=p.1
      · have hrow:p.2<j∨j+1<p.2:=by omega
        rcases hrow with h|h
        · exact Or.inr (Or.inr (by have :=S.row_gap h; omega))
        · exact Or.inr (Or.inl (by have :=S.row_gap h; omega))
      · exact Or.inl he
    have hh:=vertical_box_clear hbase hd (small_box (S:=S) (p:=p) hq)
    intro h
    exact hh (close_mono hvf hqf (by decide) (by decide : (4:Int)^5≤4^9) (close_symm h))

theorem widened_vertical_query {S : GridScale} (G : GridFamily S) (i j : Nat)
    {p : Point} {q : Vec} (hq : Future q ∧ closeSq (2^77) unitK q)
    {F : Frame} (hF : F∈(widen (verticalCells G (0,j))).map (compose (eastFrame i))) :
    shift (macroFrame p.1 (S.row p.2)) q≠F.c0 := by
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hF
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>vertical_actual _ _ _ h) hd
  have hg:=vertical_query_clear G i j (p:=p) hq hv
  have ht:=shift_walk (eastFrame i) (east_frame_valid i) hw
  change shift (macroFrame p.1 (S.row p.2)) q≠shift (eastFrame i) D.c0
  rw [←east_frame_action_all] at hg
  exact no_query_open hg ht (by omega)

end HyperbolicBugma.PackedSmallRegion

import PackedSmallRegion
import FermiIncidentModuleClear
import FermiGridSides
namespace HyperbolicBugma.PackedRouteGap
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
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedSmallRegion HyperbolicBugma.PriorityAtlas
open HyperbolicBugma.FermiRayContinuation HyperbolicBugma.FermiRayBounds HyperbolicBugma.FermiAllCardinals
open HyperbolicBugma.FermiIncidentModuleClear HyperbolicBugma.CardinalRayGap
open HyperbolicBugma.FermiStrongGridHorizontal HyperbolicBugma.FermiAxisNearest
open HyperbolicBugma.FermiStripClearance HyperbolicBugma.FermiGridEdgeGap HyperbolicBugma.FermiGridSides
open HyperbolicBugma.FermiTemplateWindow (xTranslate)
open HyperbolicBugma.ActualCenterRoute HyperbolicBugma.CutArmRay
open HyperbolicBugma.GridDirectedEdges HyperbolicBugma.FermiMacroLinks HyperbolicBugma.FermiRightEndpoint
open HyperbolicBugma.FermiBoost HyperbolicBugma.FermiLocalCoordinates
set_option maxHeartbeats 50000
set_option maxRecDepth 1024

theorem distinct_box_no_contact {S : GridScale} {p q : Point} (hpq : p≠q) {u v : Vec}
    (hu : BoxTube S p.1 p.2 u) (hv : BoxTube S q.1 q.2 v) : u≠v ∧ ¬originalEdge u v := by
  have hd:p.1≠q.1∨p.2≠q.2:=by
    rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩; simp_all [Prod.mk.injEq]; omega
  exact halo_no_contact (box_pair_clear hd hu hv) (Walk.nil hu.1) (Walk.nil hv.1) (by decide)

theorem horiz_nonincident_box_gap {S : GridScale} {i j : Nat} (H : HorizontalTemplate S j)
    {p : Point} (h : p≠(i,j)∧p≠(i+1,j)) {u v : Vec}
    (hu : u∈H.cells) (hv : BoxTube S p.1 p.2 v) : ¬closeSq (4^9) (xTranslate i u) v := by
  apply horizontal_box_clear (H:=H) _ hu hv
  rcases p with ⟨a,b⟩; simp [Prod.mk.injEq] at h; omega

theorem vert_nonincident_box_gap {S : GridScale} (G : GridFamily S) (i j : Nat)
    {p : Point} (h : p≠(i,j)∧p≠(i,j+1)) {u v : Vec}
    (hu : u∈verticalCells G (i,j)) (hv : BoxTube S p.1 p.2 v) : ¬closeSq (4^9) u v := by
  obtain ⟨r,hr,hrb,rfl⟩:=vertical_member _ _ _ hu
  change S.row j+S.V≤r at hr
  change r≤S.row j+S.V+(S.step-2*S.V) at hrb
  have hstep:=S.stepV
  have hrb':r+S.V≤S.row (j+1):=by rw [S.row_succ]; omega
  have hbase:S.base≤r:=by unfold GridScale.row at hr; omega
  apply vertical_box_clear hbase _ hv
  rcases p with ⟨a,b⟩
  change i≠a∨r+2*S.k≤S.row b∨S.row b+2*S.k≤r
  by_cases hc:i=a
  · subst a
    have hb:b≠j∧b≠j+1:=by simpa using h
    have hx:b<j∨j+1<b:=by omega
    rcases hx with hx|hx
    · exact Or.inr (Or.inr (by have :=S.row_gap hx; omega))
    · exact Or.inr (Or.inl (by have :=S.row_gap hx; omega))
  · exact Or.inl hc

theorem wrong_vertical_ray_gap (S : GridScale) {d e : Fin 4} (hne : d≠e)
    {n m : Nat} (hn:S.V≤n) :
    ¬closeSq (4^9) (shift (cardFrame d) (eastCenter n)) (shift (cardFrame e) (eastCenter m)) := by
  have hF:=shift_future _ (card_frame_valid d).1 (card_frame_valid d).2.2 (ray_actual n).2
  have hG:=shift_future _ (card_frame_valid e).1 (card_frame_valid e).2.2 (ray_actual m).2
  have hFar:=vertical_card_far S hn d
  have hT : 0<S.T:=by have :=S.hT; omega
  by_cases hm:closeSq S.T unitK (shift (cardFrame e) (eastCenter m))
  · exact radial_exclusion hF hG unitK_future (by omega) (by decide)
      (by have :=S.hRT; omega) hm hFar
  · have hf:¬closeSq S.T unitK (shift (cardFrame d) (eastCenter n)):=by
      intro hc
      exact hFar (close_mono unitK_future hF (by omega) (by have :=S.hRT; omega) hc)
    exact different_cardinal_far hne hT (by decide)
      (by have h:=Int.mul_self_le_mul_self (show 0≤(2^120:Int) by decide) S.hT; omega) hf hm

theorem vertical_old_gap (S : GridScale) {d : Fin 4} {n : Nat} (hn:S.V≤n)
    {v : Vec} (hv:Future v) (hNear:closeSq (768*S.R) unitK v) :
    ¬closeSq (4^9) (shift (cardFrame d) (eastCenter n)) v := by
  have hF:=shift_future _ (card_frame_valid d).1 (card_frame_valid d).2.2 (ray_actual n).2
  exact radial_exclusion hF hv unitK_future (by have :=S.hRT; have :=S.hT; omega) (by decide)
    (by have :=S.hRT; have :=S.hT; omega) hNear (vertical_card_far S hn d)

theorem vert_wrong_device_local {S : GridScale} (G : GridFamily S) (j : Nat) (lock : Bool)
    {d k : Fin 4} (hd : d≠cutSector lock k) {n : Nat} (hn:S.V≤n)
    {v : Vec} (hv:v∈(G.device j lock).arms k) :
    ¬closeSq (4^9) (shift (cardFrame d) (eastCenter n)) v := by
  let D:=G.device j lock
  rcases D.splitArm k v hv with h|⟨m,hm,_⟩
  · exact vertical_old_gap S hn (D.oldBound k v h).1 (D.oldBound k v h).2.2
  · rw [hm]
    exact wrong_vertical_ray_gap S hd hn


theorem hor_hor_gap {S : GridScale} (G : GridFamily S) {i j k r : Nat}
    (h : i≠k∨j≠r) {u v : Vec} (hu:u∈horizontalCells G (i,j)) (hv:v∈horizontalCells G (k,r)) :
    ¬closeSq (4^9) u v := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hv
  by_cases hh:j≠r
  · exact horizontal_edges_nonincident (Or.inl hh) _ _ ha hb
  · have he:j=r:=by omega
    subst r
    have hik:i≠k:=by omega
    by_cases hi:i+1=k
    · subst k
      exact horizontal_neighbor_clear _ _ ha hb
    · by_cases hk:k+1=i
      · subst i
        intro hc
        exact horizontal_neighbor_clear _ _ hb ha (close_symm hc)
      · exact horizontal_edges_nonincident (by omega : j≠j∨i+2≤k∨k+2≤i) _ _ ha hb

theorem vert_vert_gap {S : GridScale} (G : GridFamily S) {i j k r : Nat}
    (h : i≠k∨j≠r) {u v : Vec} (hu:u∈verticalCells G (i,j)) (hv:v∈verticalCells G (k,r)) :
    ¬closeSq (4^9) u v := by
  obtain ⟨a,ha,ha',rfl⟩:=vertical_member _ _ _ hu
  obtain ⟨b,hb,hb',rfl⟩:=vertical_member _ _ _ hv
  change S.row j+S.V≤a at ha
  change a≤S.row j+S.V+(S.step-2*S.V) at ha'
  change S.row r+S.V≤b at hb
  change b≤S.row r+S.V+(S.step-2*S.V) at hb'
  have hSa:S.base≤a:=by unfold GridScale.row at ha; omega
  have hSb:S.base≤b:=by unfold GridScale.row at hb; omega
  by_cases hh:i=k
  · subst k
    have hj:j≠r:=by omega
    have hstep:=S.stepV
    rcases Nat.lt_or_gt_of_ne hj with hj|hj
    · have hm:S.row (j+1)≤S.row r:=by
        unfold GridScale.row; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      rw [S.row_succ] at hm
      exact vertical_same_column_clear S (by omega)
    · have hm:S.row (r+1)≤S.row j:=by
        unfold GridScale.row; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      rw [S.row_succ] at hm
      intro hc
      exact vertical_same_column_clear S (by omega : b+S.V≤a) (close_symm hc)
  · exact vertical_distinct_columns_clear S hh hSa

theorem hor_vert_gap {S : GridScale} (G : GridFamily S) {i j k r : Nat}
    {u v : Vec} (hu:u∈horizontalCells G (i,j)) (hv:v∈verticalCells G (k,r)) :
    ¬closeSq (4^9) u v := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
  obtain ⟨b,_,_,rfl⟩:=vertical_member _ _ _ hv
  exact (G.horiz j).cellVertClear i a ha k b

theorem edgeLocal_near {S : GridScale} (G : GridFamily S) (p q : Point) {F : Frame}
    (hf : F∈edgeLocal G p q) :
    ∃ v∈linkedCells G p q,∃ n≤3,Walk v F.c0 n := by
  unfold edgeLocal at hf
  unfold linkedCells
  split at hf
  · have h : q.1=p.1+1:=by assumption
    rw [if_pos h]
    obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hf
    obtain ⟨v,hv,n,hn,hw⟩:=widen_near (G.horiz p.2).cellActual hd
    refine ⟨xTranslate p.1 v,List.mem_map.mpr ⟨v,hv,rfl⟩,n,hn,?_⟩
    rw [←east_frame_action_all]
    exact shift_walk _ (east_frame_valid _) hw
  · have h : ¬q.1=p.1+1:=by assumption
    rw [if_neg h]
    split at hf
    · have he : q.2=p.2+1:=by assumption
      rw [if_pos he]
      obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hf
      obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>vertical_actual _ _ _ h) hd
      refine ⟨xTranslate p.1 v,?_,n,hn,?_⟩
      · unfold verticalCells; rw [vertical_template]
        exact List.mem_map.mpr ⟨v,hv,rfl⟩
      · rw [←east_frame_action_all]
        exact shift_walk _ (east_frame_valid _) hw
    · have he:¬q.2=p.2+1:=by assumption
      rw [if_neg he]
      split at hf
      · have he':p.1=q.1+1:=by assumption
        rw [if_pos he']
        obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hf
        obtain ⟨v,hv,n,hn,hw⟩:=widen_near (G.horiz q.2).cellActual hd
        refine ⟨xTranslate q.1 v,List.mem_reverse.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩),n,hn,?_⟩
        rw [←east_frame_action_all]
        exact shift_walk _ (east_frame_valid _) hw
      · have he':¬p.1=q.1+1:=by assumption
        rw [if_neg he']
        obtain ⟨D,hd,rfl⟩:=List.mem_map.mp hf
        obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>vertical_actual _ _ _ h) hd
        refine ⟨xTranslate q.1 v,?_,n,hn,?_⟩
        · rw [List.mem_reverse]; unfold verticalCells; rw [vertical_template]
          exact List.mem_map.mpr ⟨v,hv,rfl⟩
        · rw [←east_frame_action_all]
          exact shift_walk _ (east_frame_valid _) hw


def edgeBase (p q : Point) : Point :=
  if q.1=p.1+1 then p else if q.2=p.2+1 then p else q

def edgeHoriz (p q : Point) : Bool := decide (q.1=p.1+1∨p.1=q.1+1)

theorem edge_normal {p q : Point} (h : GridEdge p q) :
    let b:=edgeBase p q
    let e:=if edgeHoriz p q then (b.1+1,b.2) else (b.1,b.2+1)
    (p=b∧q=e)∨(q=b∧p=e) := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,r⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simp [edgeBase,edgeHoriz]
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    simp [edgeBase,edgeHoriz,show ¬k=k+1+1 by omega]
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simp [edgeBase,edgeHoriz]
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    simp [edgeBase,edgeHoriz,show ¬r=r+1+1 by omega]

theorem linked_normal {S : GridScale} (G : GridFamily S) {p q : Point} (h : GridEdge p q) {v : Vec}
    (hv : v∈linkedCells G p q) :
    if edgeHoriz p q then v∈horizontalCells G (edgeBase p q) else v∈verticalCells G (edgeBase p q) := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,r⟩
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simpa [edgeBase,edgeHoriz,linkedCells] using hv
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    simpa [edgeBase,edgeHoriz,linkedCells,show ¬k=k+1+1 by omega] using hv
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simpa [edgeBase,edgeHoriz,linkedCells] using hv
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    simpa [edgeBase,edgeHoriz,linkedCells,show ¬r=r+1+1 by omega] using hv

theorem point_ne_coords {p q : Point} (h : p≠q) : p.1≠q.1∨p.2≠q.2 := by
  rcases p with ⟨a,b⟩; rcases q with ⟨c,d⟩; simp_all [Prod.mk.injEq]; omega

theorem different_edges_gap {S : GridScale} (G : GridFamily S) {p q r t : Point}
    (hp : GridEdge p q) (hr : GridEdge r t)
    (hd : ¬((p=r∧q=t)∨(p=t∧q=r))) {u v : Vec} (hu:u∈linkedCells G p q) (hv:v∈linkedCells G r t) :
    ¬closeSq (4^9) u v := by
  have hu':=linked_normal G hp hu
  have hv':=linked_normal G hr hv
  have hdiff : edgeHoriz p q=edgeHoriz r t→edgeBase p q≠edgeBase r t := by
    intro hdir hbase
    have h1:=edge_normal hp
    have h2:=edge_normal hr
    dsimp only at h1 h2
    rw [←hdir,←hbase] at h2
    rcases h1 with ⟨h1,h2'⟩|⟨h1,h2'⟩ <;> rcases h2 with ⟨h3,h4⟩|⟨h3,h4⟩
    · exact hd (Or.inl ⟨h1.trans h3.symm,h2'.trans h4.symm⟩)
    · exact hd (Or.inr ⟨h1.trans h3.symm,h2'.trans h4.symm⟩)
    · exact hd (Or.inr ⟨h2'.trans h4.symm,h1.trans h3.symm⟩)
    · exact hd (Or.inl ⟨h2'.trans h4.symm,h1.trans h3.symm⟩)
  cases h1:edgeHoriz p q <;> cases h2:edgeHoriz r t
  · have hb:=hdiff (h1.trans h2.symm)
    simp only [h1,h2,Bool.false_eq_true,if_false] at hu' hv'
    exact vert_vert_gap G (point_ne_coords hb) hu' hv'
  · simp only [h1,h2,Bool.false_eq_true,if_false,if_true] at hu' hv'
    intro hh; exact hor_vert_gap G hv' hu' (close_symm hh)
  · simp only [h1,h2,Bool.false_eq_true,if_false,if_true] at hu' hv'
    exact hor_vert_gap G hu' hv'
  · have hb:=hdiff (h1.trans h2.symm)
    simp only [h1,h2,if_true] at hu' hv'
    exact hor_hor_gap G (point_ne_coords hb) hu' hv'

theorem different_edge_halos {S : GridScale} (G : GridFamily S) {p q r t : Point}
    (hp : GridEdge p q) (hr : GridEdge r t)
    (hd : ¬((p=r∧q=t)∨(p=t∧q=r))) {A B : Frame}
    (ha:A∈edgeLocal G p q) (hb:B∈edgeLocal G r t) :
    A.c0≠B.c0 ∧ ¬originalEdge A.c0 B.c0 := by
  obtain ⟨u,hu,m,hm,hw⟩:=edgeLocal_near G p q ha
  obtain ⟨v,hv,n,hn,hz⟩:=edgeLocal_near G r t hb
  exact halo_no_contact (different_edges_gap G hp hr hd hu hv) hw hz (by omega)


theorem edge_nonincident_box_gap {S : GridScale} (G : GridFamily S) {p q r : Point}
    (hp : GridEdge p q) (hr : r≠p∧r≠q) {u v : Vec}
    (hu:u∈linkedCells G p q) (hv:BoxTube S r.1 r.2 v) : ¬closeSq (4^9) u v := by
  have he:=edge_normal hp
  dsimp only at he
  have hu':=linked_normal G hp hu
  cases hd:edgeHoriz p q
  · simp only [hd,Bool.false_eq_true,if_false] at he hu'
    have hh:r≠edgeBase p q∧r≠((edgeBase p q).1,(edgeBase p q).2+1):=by
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [←h2,←h1] <;> first | exact hr | exact ⟨hr.2,hr.1⟩
    exact vert_nonincident_box_gap G _ _ hh hu' hv
  · simp only [hd,if_true] at he hu'
    have hh:r≠edgeBase p q∧r≠((edgeBase p q).1+1,(edgeBase p q).2):=by
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [←h2,←h1] <;> first | exact hr | exact ⟨hr.2,hr.1⟩
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu'
    exact horiz_nonincident_box_gap (G.horiz (edgeBase p q).2) hh ha hv

theorem edge_nonincident_box_halo {S : GridScale} (G : GridFamily S) {p q r : Point}
    (hp : GridEdge p q) (hr : r≠p∧r≠q) {F : Frame} {v : Vec}
    (hF:F∈edgeLocal G p q) (hv:BoxTube S r.1 r.2 v) : F.c0≠v ∧ ¬originalEdge F.c0 v := by
  obtain ⟨u,hu,n,hn,hw⟩:=edgeLocal_near G p q hF
  exact halo_no_contact (edge_nonincident_box_gap G hp hr hu hv) hw (Walk.nil hv.1) (by omega)


/-- Local content at a vertex that is not the connector's own ray.
It is either safely near the native chart, or lies on a wrong cardinal. -/
def WrongLocal (S : GridScale) (d : Fin 4) (v : Vec) : Prop :=
    (Future v ∧ closeSq (768*S.R) unitK v) ∨
    ∃ e : Fin 4,∃ n,e≠d∧v=shift (cardFrame e) (eastCenter n)

theorem horiz_left_local_gap {S : GridScale} (G : GridFamily S) (i j : Nat)
    {u v : Vec} (hu:u∈horizontalCells G (i,j)) (hv:WrongLocal S 0 v) :
    ¬closeSq (4^9) u (shift (macroFrame i (S.row j)) v) := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
  let T:=eastFrame i
  have hT:=east_frame_valid i
  change ¬closeSq (4^9) (xTranslate i a) (shift (compose T (southFrame (S.row j))) v)
  rw [←shift_compose,←east_frame_action_all]
  intro hc
  have hc':= (shift_close T hT.1 _ _ _).mp hc
  rcases hv with ⟨hF,hb⟩|⟨d,n,hd,rfl⟩
  · let H:=southFrame (S.row j)
    have hH:=south_frame_valid (S.row j)
    have hf:=shift_future H hH.1 hH.2.2 hF
    have hh:=(shift_close H hH.1 unitK v _).mpr hb
    rw [shift_unit_center,south_center] at hh
    exact horizontal_old_module_clear (G.horiz j) ha hf (Or.inl hh) hc'
  · exact horizontal_wrong_left_ray_clear (G.horiz j) ha hd n hc'

theorem horiz_right_local_gap {S : GridScale} (G : GridFamily S) (i j : Nat)
    {u v : Vec} (hu:u∈horizontalCells G (i,j)) (hv:WrongLocal S 2 v) :
    ¬closeSq (4^9) u (shift (macroFrame (i+1) (S.row j)) v) := by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hu
  let T:=eastFrame i
  have hT:=east_frame_valid i
  change ¬closeSq (4^9) (xTranslate i a) (shift (compose (eastFrame (i+1)) (southFrame (S.row j))) v)
  rw [east_frame_add,compose_assoc,←shift_compose,←east_frame_action_all]
  intro hc
  have hc':= (shift_close T hT.1 _ _ _).mp hc
  rcases hv with ⟨hF,hb⟩|⟨d,n,hd,rfl⟩
  · let H:=rightFrame (S.row j)
    have hH:=right_frame_valid (S.row j)
    have hf:=shift_future H hH.1 hH.2.2 hF
    have hh:=(shift_close H hH.1 unitK v _).mpr hb
    rw [shift_unit_center] at hh
    change closeSq (768*S.R) (macroFrame 1 (S.row j)).c0 (shift H v) at hh
    rw [macro_center] at hh
    exact horizontal_old_module_clear (G.horiz j) ha hf (Or.inr hh) hc'
  · exact horizontal_wrong_right_ray_clear (G.horiz j) ha hd n hc'

theorem vertical_local_gap {S : GridScale} (G : GridFamily S) (i j : Nat)
    {u v : Vec} (hu:u∈verticalCells G (i,j)) (hv:WrongLocal S 1 v) :
    ¬closeSq (4^9) u (shift (macroFrame i (S.row j)) v) := by
  obtain ⟨r,hr,hrb,rfl⟩:=vertical_member _ _ _ hu
  change S.row j+S.V≤r at hr
  let n:=r-S.row j
  have hn:S.V≤n:=by dsimp [n]; omega
  have he:S.row j+n=r:=by dsimp [n]; omega
  have hc:shift (macroFrame i (S.row j)) (shift (cardFrame 1) (eastCenter n))=anchor i r:=by rw [macro_south_ray,he]
  rw [←hc]
  have hF:=macro_valid i (S.row j)
  intro hh
  have hh':=(shift_close _ hF.1 _ _ _).mp hh
  rcases hv with ⟨hv,hb⟩|⟨d,m,hd,rfl⟩
  · exact vertical_old_gap S hn hv hb hh'
  · exact wrong_vertical_ray_gap S (Ne.symm hd) hn hh'

theorem vertical_upper_gap {S : GridScale} (G : GridFamily S) (i j : Nat)
    {u v : Vec} (hu:u∈verticalCells G (i,j)) (hv:WrongLocal S 3 v) :
    ¬closeSq (4^9) u (shift (macroFrame i (S.row (j+1))) v) := by
  obtain ⟨r,hr,hrb,rfl⟩:=vertical_member _ _ _ hu
  change S.row j+S.V≤r at hr
  change r≤S.row j+S.V+(S.step-2*S.V) at hrb
  have hstep:=S.stepV
  have hrb':r+S.V≤S.row (j+1):=by rw [S.row_succ]; omega
  let n:=S.row (j+1)-r
  have hn:S.V≤n:=by dsimp [n]; omega
  have he:r+n=S.row (j+1):=by dsimp [n]; omega
  have hc:shift (macroFrame i (S.row (j+1))) (shift (cardFrame 3) (eastCenter n))=anchor i r:=by
    rw [←he]; exact macro_north_ray i r n
  rw [←hc]
  have hF:=macro_valid i (S.row (j+1))
  intro hh
  have hh':=(shift_close _ hF.1 _ _ _).mp hh
  rcases hv with ⟨hv,hb⟩|⟨d,m,hd,rfl⟩
  · exact vertical_old_gap S hn hv hb hh'
  · exact wrong_vertical_ray_gap S (Ne.symm hd) hn hh'


theorem wrong_link_gap {S : GridScale} (G : GridFamily S) {p q : Point} (hp : GridEdge p q)
    {u v : Vec} (hu:u∈linkedCells G p q) (hv : WrongLocal S (dirOf p q) v) :
    ¬closeSq (4^9) u (shift (macroFrame p.1 (S.row p.2)) v) := by
  rcases p with ⟨i,j⟩; rcases q with ⟨k,r⟩
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  · change k=i+1 at h1; change r=j at h2; subst k; subst r
    simp only [linkedCells,dirOf,if_true] at hu hv
    exact horiz_left_local_gap G i j hu hv
  · change i=k+1 at h1; change j=r at h2; subst i; subst j
    have h : ¬k=k+1+1:=by omega
    simp only [linkedCells,dirOf,h,if_false,if_true,show ¬r=r+1 by omega,List.mem_reverse] at hu hv
    exact horiz_right_local_gap G k r hu hv
  · change k=i at h1; change r=j+1 at h2; subst k; subst r
    simp only [linkedCells,dirOf,show ¬i=i+1 by omega,if_false,if_true] at hu hv
    exact vertical_local_gap G i j hu hv
  · change i=k at h1; change j=r+1 at h2; subst i; subst j
    simp only [linkedCells,dirOf,show ¬k=k+1 by omega,show ¬r=r+1+1 by omega,if_false,List.mem_reverse] at hu hv
    exact vertical_upper_gap G k r hu hv

/-- No side leakage from an incident connector to any wrong-side local
    content; both centerline neighborhoods may be widened by three. -/
theorem wrong_link_halo_gap {S : GridScale} (G : GridFamily S) {p q : Point}
    (hp : GridEdge p q) {A : Frame} (ha:A∈edgeLocal G p q)
    {v B : Vec} (hv:WrongLocal S (dirOf p q) v)
    {n : Nat} (hn:n≤3) (hB:Walk v B n) :
    A.c0≠shift (macroFrame p.1 (S.row p.2)) B ∧
      ¬originalEdge A.c0 (shift (macroFrame p.1 (S.row p.2)) B) := by
  obtain ⟨u,hu,m,hm,hw⟩:=edgeLocal_near G p q ha
  have hG:=macro_valid p.1 (S.row p.2)
  exact halo_no_contact (wrong_link_gap G hp hu hv) hw (shift_walk _ hG hB) (by omega)

theorem device_wrong_local {S : GridScale} (G : GridFamily S) {p : Point} {lock : Bool}
    {d i : Fin 4} (hd : cutSector lock i≠d) {v : Vec} (hv:v∈(G.device p.2 lock).arms i) :
    WrongLocal S d v := by
  let D:=G.device p.2 lock
  rcases D.splitArm i v hv with h|⟨n,hn,_⟩
  · exact Or.inl ⟨(D.oldBound i v h).1,(D.oldBound i v h).2.2⟩
  · exact Or.inr ⟨cutSector lock i,n,hd,hn⟩

theorem blank_wrong_local {S : GridScale} (G : GridFamily S) {p : Point}
    {d i : Fin 4} (hd : i≠d) {v : Vec} (hv:v∈emptySpoke (G.horiz p.2) i) :
    WrongLocal S d v := by
  obtain ⟨_,_,_,n,hn⟩:=empty_spoke_cell (G.horiz p.2) i hv
  exact Or.inr ⟨i,n,hd,hn⟩

theorem wrong_arm_edge_no_contact {S : GridScale} (G : GridFamily S) {p q : Point} (hp : GridEdge p q)
    {A : Frame} (ha:A∈edgeLocal G p q) {lock : Bool} {i : Fin 4} (hd:cutSector lock i≠dirOf p q)
    {B : Frame} (hb:B∈widen ((G.device p.2 lock).arms i)) :
    A.c0≠shift (macroFrame p.1 (S.row p.2)) B.c0 ∧
      ¬originalEdge A.c0 (shift (macroFrame p.1 (S.row p.2)) B.c0) := by
  let D:=G.device p.2 lock
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>⟨(D.armBound i v h).1,(D.armBound i v h).2.1⟩) hb
  exact wrong_link_halo_gap G hp ha (device_wrong_local G hd hv) hn hw

theorem wrong_spoke_edge_no_contact {S : GridScale} (G : GridFamily S) {p q : Point} (hp : GridEdge p q)
    {A : Frame} (ha:A∈edgeLocal G p q) {i : Fin 4} (hd:i≠dirOf p q)
    {B : Frame} (hb:B∈widen (emptySpoke (G.horiz p.2) i)) :
    A.c0≠shift (macroFrame p.1 (S.row p.2)) B.c0 ∧
      ¬originalEdge A.c0 (shift (macroFrame p.1 (S.row p.2)) B.c0) := by
  obtain ⟨v,hv,n,hn,hw⟩:=widen_near (fun v h=>⟨(empty_spoke_cell (G.horiz p.2) i h).1,(empty_spoke_cell (G.horiz p.2) i h).2.1⟩) hb
  exact wrong_link_halo_gap G hp ha (blank_wrong_local G hd hv) hn hw

end HyperbolicBugma.PackedRouteGap

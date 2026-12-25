import PackedTemplateBounds
import PackedLabels
import PackedArmQueryGap
import PackedPrefixSeparation
namespace HyperbolicBugma.PackedTagGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep HyperbolicBugma.Periodic
open HyperbolicBugma.GadgetSource HyperbolicBugma.PackedGridPlan HyperbolicBugma.PackedWireList HyperbolicBugma.HubPacking
open HyperbolicBugma.PackedLabels HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.NativePrefixFrames HyperbolicBugma.FermiMacroFrames
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.PackedSmallRegion
open HyperbolicBugma.PackedRouteGap HyperbolicBugma.PackedSameSiteGap HyperbolicBugma.PackedContactTransport
open HyperbolicBugma.PackedNativeCover HyperbolicBugma.PackedPrefixSeparation HyperbolicBugma.PackedArmQueryGap
open HyperbolicBugma.FermiDeviceTemplates HyperbolicBugma.FermiEmptyModule HyperbolicBugma.FermiGridSeparation
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.ActualCenterRoute HyperbolicBugma.ActualRouteFrames
open HyperbolicBugma.FieldMetric HyperbolicBugma.LorentzCone HyperbolicBugma.SampleMargins
open HyperbolicBugma.StripRoutes HyperbolicBugma.HaloFrameAtlas HyperbolicBugma.ComputedEdges
open HyperbolicBugma.GridDirectedEdges HyperbolicBugma.PackedTemplateBounds
open HyperbolicBugma.CutArmRay
set_option maxRecDepth 10000
set_option maxHeartbeats 100000

theorem tagFrames_mem {f : Frame→Frame} {xs : List Frame} {z : Option Node} {v : Vec} {n : Node}
    (h : (v,n)∈tagFrames f xs z) : z=some n ∧ ∃ F∈xs,(f F).c0=v := by
  cases z with
  | none=>simp [tagFrames] at h
  | some a=>
    obtain ⟨F,hF,he⟩:=List.mem_map.mp h
    have hh:=Prod.mk.inj he
    exact ⟨congrArg some hh.2,⟨F,hF,hh.1⟩⟩

theorem cut_local_native : ∀ lock : Bool,∀ i : Fin 4,cutLocal lock i∈nativeFrames lock := by native_decide

theorem cut_tag_box {S : GridScale} {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) {v : Vec} {n : Node} (h:(v,n)∈cutTags (S:=S) hI B p lock) :
    BoxTube S p.1 p.2 v := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
  obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem hi
  simp only [List.mem_singleton] at hF
  subst F
  rw [←hEq]
  have hC:=native_bound (cut_local_native lock i)
  have hP : (2^110:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  exact install_box hC.1 (close_mono unitK_future hC.1 (by decide) hP hC.2)

theorem prefix_tag_box {S : GridScale} {I : Instance} {w : Nat} (hI : Valid I) (B : Bandwidth I w)
    (p : Point) (lock : Bool) {v : Vec} {n : Node} (h:(v,n)∈prefixTags (S:=S) hI B p lock) :
    BoxTube S p.1 p.2 v := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp h
  obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem hi
  have hf:F∈allPrefixFrames lock i:=List.mem_of_mem_drop hF
  have hh:=prefix_bound (List.mem_flatMap.mpr ⟨i,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) i,hf⟩)
  rw [←hEq]
  have hP : (2^110:Int)≤(2^64)*S.R:=by have :=S.hRT; have :=S.hT; omega
  exact install_box hh.1 (close_mono unitK_future hh.1 (by decide) hP hh.2)

theorem arm_tag_box {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) (p : Point) (lock : Bool) {v : Vec} {n : Node}
    (h:(v,n)∈armTags G hI B p lock) : BoxTube S p.1 p.2 v := by
  obtain ⟨i,hi,hF'⟩:=List.mem_flatMap.mp h
  obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem hF'
  have hmem:F∈armLocal G p (PackedQueryExact.roleOf lock) []:=by
    rw [PackedQueryExact.arm_role,widen_flatMap]
    exact List.mem_flatMap.mpr ⟨i,hi,hF⟩
  obtain ⟨hf,hb⟩:=armLocal_bound G p _ _ hmem
  rw [←hEq]
  exact install_box hf hb

theorem terminal_small (d : Fin 4) : Future (nextFrame origin d.val).c0 ∧
    closeSq (2^77) unitK (nextFrame origin d.val).c0 := by
  have hf : frameValid origin:=⟨HyperbolicBugma.FramePorts.origin_gram,HyperbolicBugma.FramePorts.origin_det,by decide⟩
  obtain ⟨hu,hv,hc⟩:=originalEdge_close (move_edge origin hf d)
  exact ⟨hv,close_mono hu hv (by decide) (by decide : (2:Int)≤2^77) hc⟩

theorem plain_tag_box {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) (p : Point) {v : Vec} {n : Node}
    (h:(v,n)∈plainTags G hI B p) : BoxTube S p.1 p.2 v := by
  unfold plainTags at h
  rcases List.mem_append.mp h with ht|hs
  · obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp ht
    obtain ⟨_,F,hF,hv⟩:=tagFrames_mem hd
    simp only [List.mem_singleton] at hF
    subst F
    rw [←hv]
    exact small_box (terminal_small d)
  · obtain ⟨d,hd,hh⟩:=List.mem_flatMap.mp hs
    obtain ⟨_,F,hF,hEq⟩:=tagFrames_mem hh
    have hmem:F∈armLocal G p .plain (activeSides hI B p):=by
      change F∈widen ((activeSides hI B p).flatMap (emptySpoke (G.horiz p.2)))
      rw [widen_flatMap]
      exact List.mem_flatMap.mpr ⟨d,hd,hF⟩
    obtain ⟨hf,hb⟩:=armLocal_bound G p _ _ hmem
    rw [←hEq]
    exact install_box hf hb

theorem site_tag_box {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) (p : Point) {v : Vec} {n : Node}
    (h:(v,n)∈siteTags G hI B p) : BoxTube S p.1 p.2 v := by
  unfold siteTags at h
  split at h
  · simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · exact cut_tag_box hI B p true h
    · exact prefix_tag_box hI B p true h
    · exact arm_tag_box G hI B p true h
  · simp only [List.mem_append] at h
    rcases h with (h|h)|h
    · exact cut_tag_box hI B p false h
    · exact prefix_tag_box hI B p false h
    · exact arm_tag_box G hI B p false h
  · exact plain_tag_box G hI B p h

theorem different_site_tags_no_contact {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hd:p≠q) {u v : Vec} {a b : Node}
    (hu:(u,a)∈siteTags G hI B p) (hv:(v,b)∈siteTags G hI B q) :
    u≠v∧¬originalEdge u v :=
  distinct_box_no_contact hd (site_tag_box G hI B p hu) (site_tag_box G hI B q hv)

theorem edge_site_tags_no_contact {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {e : OwnedEdge B} {p : Point} (hp:p≠e.src∧p≠e.dst)
    {u v : Vec} {a b : Node}
    (hu:(u,a)∈tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire)))
    (hv:(v,b)∈siteTags G hI B p) :
    u≠v∧¬originalEdge u v := by
  obtain ⟨_,F,hF,he⟩:=tagFrames_mem hu
  rw [←he]
  exact edge_nonincident_box_halo G e.adjacent hp hF (site_tag_box G hI B p hv)


def Contact (u v : Vec) : Prop := u=v∨originalEdge u v

theorem no_contact_neg {u v : Vec} (h:u≠v∧¬originalEdge u v) : ¬Contact u v :=
  fun hp=>hp.elim h.1 h.2

theorem contact_symm {u v : Vec} (h : Contact u v) : Contact v u := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (originalEdge_symm h)

theorem old_768_near (S : GridScale) {v : Vec}
    (hF:Future v) (h:closeSq (2^110) unitK v) : closeSq (768*S.R) unitK v :=
  close_mono unitK_future hF (by decide) (by have :=S.hT; have :=S.hRT; omega) h

theorem old_connector_no_contact {S : GridScale} (G : GridFamily S) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) {v : Vec} (hv:Future v) (hNear:closeSq (2^110) unitK v) :
    ¬Contact F.c0 (shift (macroFrame p.1 (S.row p.2)) v) :=
  no_contact_neg (wrong_link_halo_gap G hp hf (Or.inl ⟨hv,old_768_near S hv hNear⟩) (by decide : (0:Nat)≤3) (Walk.nil hv))

theorem cut_connector_no_contact {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) (lock : Bool) {v : Vec} {z : Node}
    (hv:(v,z)∈cutTags (S:=S) hI B p lock) : ¬Contact F.c0 v := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
  obtain ⟨_,D,hD,hEq⟩:=tagFrames_mem hi
  simp only [List.mem_singleton] at hD
  subst D
  have hh:=native_bound (cut_local_native lock i)
  rw [←hEq]
  exact old_connector_no_contact G hp hf hh.1 hh.2

theorem prefix_connector_no_contact {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) (lock : Bool) {v : Vec} {z : Node}
    (hv:(v,z)∈prefixTags (S:=S) hI B p lock) : ¬Contact F.c0 v := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
  obtain ⟨_,D,hD,hEq⟩:=tagFrames_mem hi
  have hD':D∈allPrefixFrames lock i:=List.mem_of_mem_drop hD
  have hh:=prefix_bound (List.mem_flatMap.mpr ⟨i,(show ∀ i : Fin 4,i∈List.finRange 4 from by decide) i,hD'⟩)
  rw [←hEq]
  exact old_connector_no_contact G hp hf hh.1 hh.2

theorem arm_connector_contact_side {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) (lock : Bool) {v : Vec} {z : Node}
    (hv:(v,z)∈armTags G hI B p lock) (hc:Contact F.c0 v) :
    sideLabel hI B p (dirOf p q)=some z := by
  obtain ⟨i,_,hi⟩:=List.mem_flatMap.mp hv
  obtain ⟨hl,D,hD,hEq⟩:=tagFrames_mem hi
  have hd:cutSector lock i=dirOf p q:=by
    apply Classical.byContradiction; intro hn
    rw [←hEq] at hc
    exact no_contact_neg (wrong_arm_edge_no_contact G hp hf hn hD) hc
  rwa [←hd]

theorem plain_connector_contact_side {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) {v : Vec} {z : Node}
    (hv:(v,z)∈plainTags G hI B p) (hc:Contact F.c0 v) :
    sideLabel hI B p (dirOf p q)=some z := by
  unfold plainTags at hv
  rcases List.mem_append.mp hv with ht|hs
  · obtain ⟨d,_,hd⟩:=List.mem_flatMap.mp ht
    obtain ⟨_,D,hD,hEq⟩:=tagFrames_mem hd
    simp only [List.mem_singleton] at hD
    subst D
    have hh:=terminal_small d
    rw [←hEq] at hc
    exact False.elim (old_connector_no_contact G hp hf hh.1 (close_mono unitK_future hh.1 (by decide) (by decide : (2:Int)^77≤2^110) hh.2) hc)
  · obtain ⟨d,_,hh⟩:=List.mem_flatMap.mp hs
    obtain ⟨hl,D,hD,hEq⟩:=tagFrames_mem hh
    have hd:d=dirOf p q:=by
      apply Classical.byContradiction; intro hn
      rw [←hEq] at hc
      exact no_contact_neg (wrong_spoke_edge_no_contact G hp hf hn hD) hc
    rwa [←hd]

theorem incident_site_tag_side {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) {p q : Point} (hp:GridEdge p q)
    {F : Frame} (hf:F∈edgeLocal G p q) {v : Vec} {z : Node}
    (hv:(v,z)∈siteTags G hI B p) (hc:Contact F.c0 v) :
    sideLabel hI B p (dirOf p q)=some z := by
  unfold siteTags at hv
  split at hv
  · simp only [List.mem_append] at hv
    rcases hv with (ht|ht)|ht
    · exact False.elim (cut_connector_no_contact G hI B hp hf true ht hc)
    · exact False.elim (prefix_connector_no_contact G hI B hp hf true ht hc)
    · exact arm_connector_contact_side G hI B hp hf true ht hc
  · simp only [List.mem_append] at hv
    rcases hv with (ht|ht)|ht
    · exact False.elim (cut_connector_no_contact G hI B hp hf false ht hc)
    · exact False.elim (prefix_connector_no_contact G hI B hp hf false ht hc)
    · exact arm_connector_contact_side G hI B hp hf false ht hc
  · exact plain_connector_contact_side G hI B hp hf hv hc

end HyperbolicBugma.PackedTagGeometry

import PackedCutLabels
namespace HyperbolicBugma.PackedCutLookup
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry HyperbolicBugma.GadgetSource
open HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion HyperbolicBugma.StripLayout
open HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan HyperbolicBugma.ActualPackedAtlas
open HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact HyperbolicBugma.PackedNativeSeparation
open HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames HyperbolicBugma.LongLock
open HyperbolicBugma.SampleMargins HyperbolicBugma.PackedLockRegions HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripStockCore HyperbolicBugma.StripCrossingView HyperbolicBugma.CutArmRay
open HyperbolicBugma.CutEndpointBridge HyperbolicBugma.PackedLabels HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.NativeGapBall HyperbolicBugma.CrossingTransport HyperbolicBugma.CrossingTheorems
open HyperbolicBugma.PackedCutLabels
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames packedAtlas lockR19 crossR19 cutLocal cutTags siteTags chartFrame labelRecords

def allCuts {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):List VecRecord :=
  (sites hI B).flatMap fun p=>match siteRole hI B p with
    | .lock=>cutTags (S:=S) hI B p true
    | .cross=>cutTags (S:=S) hI B p false
    | .plain=>[]

theorem allCuts_mem {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {r:VecRecord} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    (H:r∈cutTags (S:=S) hI B p lock):r∈allCuts (S:=S) hI B:=by
  apply List.mem_flatMap.mpr
  exact ⟨p,hp,by cases lock <;> simpa [roleOf,hr] using H⟩

theorem allCuts_view {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {r:VecRecord} (H:r∈allCuts (S:=S) hI B):
    ∃ p∈sites hI B,∃ lock:Bool,siteRole hI B p=roleOf lock ∧r∈cutTags (S:=S) hI B p lock:=by
  obtain ⟨p,hp,hr⟩:=List.mem_flatMap.mp H
  cases he:siteRole hI B p with
  | lock=>exact ⟨p,hp,true,he,by simpa [he] using hr⟩
  | cross=>exact ⟨p,hp,false,he,by simpa [he] using hr⟩
  | plain=>simp [he] at hr

theorem generic_find (xs:List VecRecord) (v:Vec) (z:Node)
    (H:(v,z)∈xs) (U:∀ y,(v,y)∈xs→y=z):
    xs.find? (fun r=>r.1==v)=some (v,z):=by
  cases he:xs.find? (fun r=>r.1==v) with
  | none=>have hh:=List.find?_eq_none.mp he (v,z) H; simp at hh
  | some r=>
    rcases r with ⟨u,y⟩
    have hrs:=List.mem_of_find?_eq_some he
    have hh:=List.find?_some (p:=fun r:VecRecord=>r.1==v) he
    have hEq:u=v:=beq_iff_eq.mp hh
    subst u
    rw [U y hrs]

theorem allCuts_find {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {i:Fin 4} {z:Node} (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    (Hz:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z):
    let v:=(chartFrame S p (cutLocal lock i)).c0
    (allCuts (S:=S) hI B).find? (fun r=>r.1==v)=some (v,z):=by
  dsimp only
  apply generic_find
  · exact allCuts_mem hI B hp hr (cut_tag_mem hI B Hz)
  · intro y H
    obtain ⟨q,hq,l,hl,H⟩:=allCuts_view hI B H
    exact cut_tag_unique (S:=S) hI B (p:=p) (q:=q) (lock:=lock) (lock':=l) (i:=i) (z:=z) (z':=y) hr hl Hz H

theorem generic_lookup_prefix (fs:Array Frame) (xs ys:List VecRecord) (q:Nat) (v:Vec) (z:Node)
    (hq:q<fs.size) (Hq:fs[q]!.c0=v) (Hfind:xs.find? (fun r=>r.1==v)=some (v,z)):
    (if q<fs.size then (((xs++ys).find? fun r=>r.1==fs[q]!.c0).map Prod.snd) else none)=some z:=by
  rw [if_pos hq,Hq,List.find?_append,Hfind]
  rfl

theorem cut_index_lookup {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {i:Fin 4} {z:Node} {q h:Nat}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    (Hz:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z)
    (hq:q<(packedAtlas G hI B).size)
    (Hq:(packedAtlas G hI B)[q]!.c0=(chartFrame S p (cutLocal lock i)).c0):
    nodeAt G hI B q h=some z:=by
  let rest:List VecRecord:=((sites hI B).flatMap (siteTags G hI B))++
    (allEdges hI B).flatMap fun e=>tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire))
  have hrec:labelRecords G hI B=allCuts (S:=S) hI B++rest:=by unfold labelRecords allCuts rest; exact List.append_assoc _ _ _
  have hex:=generic_lookup_prefix (packedAtlas G hI B) (allCuts (S:=S) hI B) rest q
    (chartFrame S p (cutLocal lock i)).c0 z hq Hq
    (allCuts_find (S:=S) hI B (p:=p) (lock:=lock) (i:=i) (z:=z) hp hr Hz)
  rw [←hrec] at hex
  exact hex

theorem local_cut_index {lock:Bool} {i:Fin 4}:
    let fs:=sourceFrames lock
    let q:=(if lock then cutPoses else normalCutPoses)[i.val]!.1
    q<fs.size ∧queryLocal lock fs[q]!.c0:=by
  cases lock
  · have h:=gap_ball_checked cross_gap_ball i.isLt (show 0<3 by decide)
    have he:crossGapPose i.val 0=normalCutPoses[i.val]! :=
      (gap_straight cross_gap_straight i.isLt (show 0<3 by decide)).1
    rw [he] at h
    exact ⟨h.1,h.2.1⟩
  · have h:=gap_ball_checked lock_gap_ball i.isLt (show 0<3 by decide)
    have he:lockGapPose i.val 0=cutPoses[i.val]! :=
      (gap_straight lock_gap_straight i.isLt (show 0<3 by decide)).1
    rw [he] at h
    exact ⟨h.1,h.2.1⟩

theorem mapped_cut_label {S:GridScale} (G:GridFamily S)
    (hFar:∀ j lock i,∀ u∈(G.device j lock).arms i,¬closeSq (2^88) unitK u)
    {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {lock:Bool} {i:Fin 4} {z:Node}
    (hp:p∈sites hI B) (hr:siteRole hI B p=roleOf lock)
    (Hz:sideLabel hI B p (cutSector lock (if lock then i else portOrder false i))=some z) (h:Nat):
    let fs:=sourceFrames lock
    let q:=(if lock then cutPoses else normalCutPoses)[i.val]!.1
    nodeAt G hI B (ProtectedEmbed.slot (queryChart S p) fs (packedAtlas G hI B) q) h=some z:=by
  dsimp only
  have E:=packed_protected_embed G hFar hI B hp hr
  obtain ⟨hq,hquery⟩:=local_cut_index (lock:=lock) (i:=i)
  obtain ⟨hj,Hframe⟩:=E.frame hq hquery
  apply cut_index_lookup G hI B hp hr Hz hj
  have he: (queryChart S p).frm (sourceFrames lock)[(if lock then cutPoses else normalCutPoses)[i.val]!.1]! = chartFrame S p (cutLocal lock i):=by unfold cutLocal chartFrame queryChart; rfl
  rw [Hframe,he]

#print axioms mapped_cut_label
end HyperbolicBugma.PackedCutLookup

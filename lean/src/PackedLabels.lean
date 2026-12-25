import PackedRegionVacancy
import NetworkNodeRecords
import PackedWideAt
namespace HyperbolicBugma.PackedLabels
open HyperbolicBugma.Game HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.GlobalGeometry HyperbolicBugma.GuardGeometry
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking HyperbolicBugma.PrivateHubExpansion
open HyperbolicBugma.StripLayout HyperbolicBugma.PackedWireList HyperbolicBugma.PackedGridPlan
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.MacroWireRoute HyperbolicBugma.FermiGridFamily
open HyperbolicBugma.FermiStrongGridScale HyperbolicBugma.PackedProtectedEmbed HyperbolicBugma.PackedQueryExact
open HyperbolicBugma.PackedNativeSeparation HyperbolicBugma.PackedSiteBox HyperbolicBugma.NativePrefixFrames
open HyperbolicBugma.LongLock HyperbolicBugma.SampleMargins HyperbolicBugma.RegionalSnapshot
open HyperbolicBugma.PackedLockRegions HyperbolicBugma.PackedRegionVacancy HyperbolicBugma.StripRoutes
open HyperbolicBugma.StripStockCore HyperbolicBugma.StripCrossingView HyperbolicBugma.GridDirectedEdges
open HyperbolicBugma.CutArmRay HyperbolicBugma.CutEndpointBridge HyperbolicBugma.NativeGapAudit
open HyperbolicBugma.FermiEmptyModule HyperbolicBugma.Periodic HyperbolicBugma.FermiMacroFrames HyperbolicBugma.AllCenters
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
attribute [local irreducible] lockFrames crossFrames packedAtlas lockR19 crossR19

def sockets (I:Instance):List Socket :=
  ((ports I).flatMap fun p=>.device p::(List.finRange 4).map fun i=>.hub p i)++[.start,.goal]

theorem sockets_spec {I:Instance} (hI:Valid I) {s:Socket}:s∈sockets I↔s.valid I:=by
  constructor
  · intro H
    rcases List.mem_append.mp H with H|H
    · obtain ⟨p,hp,H⟩:=List.mem_flatMap.mp H
      rcases List.mem_cons.mp H with rfl|H
      · exact ports_spec.mp hp
      · obtain ⟨d,_,rfl⟩:=List.mem_map.mp H
        exact ports_spec.mp hp
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
      rcases H with rfl|rfl
      · exact hI.start
      · exact hI.goal
  · intro H
    cases s with
    | start=>exact List.mem_append.mpr (Or.inr (by simp))
    | goal=>exact List.mem_append.mpr (Or.inr (by simp))
    | device p=>exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨p,ports_spec.mpr H,List.mem_cons.mpr (Or.inl rfl)⟩))
    | hub p i=>exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨p,ports_spec.mpr H,List.mem_cons.mpr
        (Or.inr (List.mem_map.mpr ⟨i,(by decide : ∀ d:Fin 4,d∈List.finRange 4) i,rfl⟩))⟩))

def roomSide (d:Fin 4):Fin 4 := if d=0 then 1 else if d=1 then 0 else if d=2 then 3 else 2

theorem roomSide_inverse : ∀ d:Fin 4,cutSector true (roomSide d)=d ∧ roomSide (cutSector true d)=d:=by decide

def socketAt {I:Instance} {w:Nat} (B:Bandwidth I w) (p:Point) (d:Fin 4):Option Socket :=
  (sockets I).find? fun s=>decide (socketSite B s=p ∧ localSide s=roomSide d)

theorem socketAt_sound {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {p:Point} {d:Fin 4} {s:Socket} (H:socketAt B p d=some s):
    s.valid I∧socketSite B s=p∧localSide s=roomSide d:=by
  have h:=List.find?_some H
  exact ⟨(sockets_spec hI).mp (List.mem_of_find?_eq_some H),of_decide_eq_true h⟩

theorem socketAt_complete {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {s:Socket} (Hs:s.valid I) :
    socketAt B (socketSite B s) (cutSector true (localSide s))=some s:=by
  unfold socketAt
  cases he:(sockets I).find? (fun a=>decide (socketSite B a=socketSite B s∧localSide a=roomSide (cutSector true (localSide s)))) with
  | none=>
    have hh:=List.find?_eq_none.mp he s ((sockets_spec hI).mpr Hs)
    simp [(roomSide_inverse _).2] at hh
  | some a=>
    have ha: a.valid I∧socketSite B a=socketSite B s∧localSide a=roomSide (cutSector true (localSide s)):=
      socketAt_sound hI B he
    have hblock:(socketPort B a).block=(socketPort B s).block:=by
      have hx:=congrArg Prod.fst ha.2.1
      change 6*(socketPort B a).block+2=6*(socketPort B s).block+2 at hx
      omega
    have hside:(socketPort B a).side=(socketPort B s).side:=ha.2.2.trans (roomSide_inverse _).2
    have heq:socketPort B a=socketPort B s:=by cases ha':socketPort B a;cases hs':socketPort B s;simp_all
    have hh:=socketPort_injective B ha.1 Hs heq
    rw [hh]

def incidentOwner {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (p:Point) (d:Fin 4):
    Option (PackedWire B):=
  ((allEdges hI B).find? fun e=>decide (e.src=p ∧ dirOf e.src e.dst=d) ||
      decide (e.dst=p ∧ reverseDir (dirOf e.src e.dst)=d)).map OwnedEdge.wire

def wireLabel {I:Instance} {w:Nat} {B:Bandwidth I w} (u:PackedWire B):Node := .stub u.val.lo 1

def sideLabel {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (p:Point) (d:Fin 4):Option Node :=
  if siteRole hI B p=.cross then some (channelNode p (roomSide d))
  else match socketAt B p d with
  | some s=>some (loc B s)
  | none=>(incidentOwner hI B p d).map wireLabel

abbrev VecRecord := Vec×Node

def tagFrames (f:Frame→Frame) (xs:List Frame) (z:Option Node):List VecRecord :=
  match z with | none=>[] | some n=>xs.map fun F=>((f F).c0,n)

def chartFrame (S:GridScale) (p:Point):Frame→Frame := compose (macroFrame p.1 (S.row p.2))

def cutLocal (lock:Bool) (i:Fin 4):Frame :=
  (sourceFrames lock)[(if lock then cutPoses else HyperbolicBugma.CrossingTransport.normalCutPoses)[i.val]!.1]!

def cutTags {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (p:Point) (lock:Bool):List VecRecord :=
  (List.finRange 4).flatMap fun i=>
    tagFrames (chartFrame S p) [cutLocal lock i] (sideLabel hI B p (cutSector lock (if lock then i else portOrder false i)))

def prefixTags {S:GridScale} {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w) (p:Point) (lock:Bool):List VecRecord :=
  (List.finRange 4).flatMap fun i=>
    tagFrames (chartFrame S p) ((allPrefixFrames lock i).drop 19) (sideLabel hI B p (cutSector lock i))

noncomputable def armTags {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (p:Point) (lock:Bool):List VecRecord :=
  (List.finRange 4).flatMap fun i=>
    tagFrames (chartFrame S p) (widen ((G.device p.2 lock).arms i)) (sideLabel hI B p (cutSector lock i))

noncomputable def plainTags {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (p:Point):List VecRecord :=
  let F:=chartFrame S p
  let terminals:=(List.finRange 4).flatMap fun d=>
    tagFrames F [nextFrame origin d.val] ((socketAt B p d).map (loc B))
  terminals++(activeSides hI B p).flatMap fun d=>
    tagFrames F (widen (emptySpoke (G.horiz p.2) d)) (sideLabel hI B p d)

noncomputable def siteTags {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (p:Point):List VecRecord :=
  match siteRole hI B p with
  | .lock=>cutTags (S:=S) hI B p true++prefixTags (S:=S) hI B p true++armTags G hI B p true
  | .cross=>cutTags (S:=S) hI B p false++prefixTags (S:=S) hI B p false++armTags G hI B p false
  | .plain=>plainTags G hI B p

noncomputable def labelRecords {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w):List VecRecord :=
  ((sites hI B).flatMap (fun p=>match siteRole hI B p with
    | .lock=>cutTags (S:=S) hI B p true
    | .cross=>cutTags (S:=S) hI B p false
    | .plain=>[]))++
  ((sites hI B).flatMap (siteTags G hI B))++
  (allEdges hI B).flatMap fun e=>tagFrames id (edgeLocal G e.src e.dst) (some (wireLabel e.wire))

noncomputable def nodeAt {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    (q _h:Nat):Option Node :=
  if q<(packedAtlas G hI B).size then
    ((labelRecords G hI B).find? fun t=>t.1==(packedAtlas G hI B)[q]!.c0).map Prod.snd
  else none

theorem nodeAt_record {S:GridScale} (G:GridFamily S) {I:Instance} {w:Nat} (hI:Valid I) (B:Bandwidth I w)
    {q h:Nat} {z:Node} (H:nodeAt G hI B q h=some z):
    q<(packedAtlas G hI B).size ∧ ((packedAtlas G hI B)[q]!.c0,z)∈labelRecords G hI B:=by
  unfold nodeAt at H
  split at H
  · rename_i hq
    rcases hh:((labelRecords G hI B).find? fun t=>t.1==(packedAtlas G hI B)[q]!.c0) with _|r
    · simp [hh] at H
    · rcases r with ⟨v,n⟩
      have hm:=List.mem_of_find?_eq_some hh
      have he:=List.find?_some hh
      simp [hh] at H
      simp at he
      subst v;subst n
      exact ⟨hq,hm⟩
  · contradiction

end HyperbolicBugma.PackedLabels

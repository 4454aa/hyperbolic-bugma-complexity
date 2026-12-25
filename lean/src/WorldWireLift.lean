import WorldWireCompute
import WorldClearGeneral
import ActionWireCore
import GoalSupportWindow
import ExtendedAllowed
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.RoomSweep HyperbolicBugma.RoomTransport HyperbolicBugma.CanonicalFrame
open HyperbolicBugma.HaloTransport HyperbolicBugma.GramInverse HyperbolicBugma.FrameUniqueness
open HyperbolicBugma.CarrierActions HyperbolicBugma.ReadAudit HyperbolicBugma.GoalSpur HyperbolicBugma.FramePorts
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
attribute [local irreducible] timerBoard timerInitialGeometry periodicAtlas pFrames

theorem worldWireMap_mem {x : Vec} (h : (worldWireMap.get? x).isSome=true) :
    x∈periodicMap 4 := by
  unfold worldWireMap at h
  simpa using (index_present.mp h)

theorem world_wire_safe_sound {kind : WindowKind} {gi : Nat} (hclass : gi∈repClass kind)
    {x : Vec} (h : worldWirePointSafe gi x=true) :
    kind.query x ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]! := by
  simp only [worldWirePointSafe,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  have hp : x∉parkedCells := fun hm=>by rw [List.contains_iff_mem.mpr hm] at h;exact Bool.noConfusion h.1.1.2
  exact ⟨extended_allowed_query hclass h.1.1.1,hp,h.1.2,h.2⟩

theorem world_wire_action_step {n : Nat} (hn : 3≤n) {kind : WindowKind} (hg : kind.good n)
    {get : Nat→Seed} (hget : StockValid n get) {e eh v vh : Nat} (hgoal : GoalLabels n e eh v vh)
    {gi : Nat} (hclass : gi∈repClass kind) {F : Frame} {p h d : Nat}
    (hG : gramValid ((kind.chart n).frm F)=true) (hD : det ((kind.chart n).frm F)=Phi.one)
    (P : FramePose n ((kind.chart n).frm F) p h)
    (ha : worldWireAction worldWireMap gi F d=true) :
    ∃ q qh,
      d<4 ∧
      (∀ j∈actionFootprint (timerInitialGeometry n) p h d,
        clearRegion (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v j) ∧
      poseStep (timerInitialGeometry n) p h d=some (q,qh) ∧
      FramePose n ((kind.chart n).frm (nextFrame F d)) q qh := by
  simp only [worldWireAction,Bool.and_eq_true,decide_eq_true_eq] at ha
  have hd:=ha.1.1
  let D : Fin 4:=⟨d,hd⟩
  let G:=(kind.chart n).frm F
  have Hsafe : ∀ x∈wordPoints F d,kind.query x ∧ x∉parkedCells ∧ x≠goalCells[0]! ∧ x≠goalCells[1]! := by
    intro x hx
    exact world_wire_safe_sound hclass (List.all_eq_true.mp ha.1.2 x hx)
  have hClear := world_clear_general hn hget hgoal hG hD P D (by
    intro x hx
    change x∈wordPoints G d at hx
    change x∈wordPoints ((kind.chart n).frm F) d at hx
    rw [chart_wordPoints] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    have H:=Hsafe y hy
    have O:=window_obstructions hn hg H.1
    exact ⟨fun hm=>H.2.1 (O.2.1.mpr hm),fun he=>H.2.2.1 (O.2.2.1.mpr he),
      fun he=>H.2.2.2 (O.2.2.2.mpr he)⟩)
  have ho:=ha.2
  unfold worldWireActionOpen at ho
  simp only [Bool.and_eq_true] at ho
  have hMem : ∀ x∈[F.c0,(nextFrame F 0).c0,(nextFrame F d).c0,(nextFrame (nextFrame F d) 0).c0],
      (kind.chart n).pt x∈periodicMap n := by
    intro x hx
    have ht:=worldWireMap_mem (List.all_eq_true.mp ho.1 x hx)
    have hw : x∈wordPoints F d := by
      unfold wordPoints
      simp only [List.mem_append]
      apply Or.inl
      simp at hx ⊢
      rcases hx with h|h|h|h <;> simp [h]
    have hQ := (Hsafe x hw).1
    exact (WindowKind.mem_iff hg hQ).mp ht
  have hA : (nextFrame G 0).c0∈periodicMap n := by
    change (nextFrame ((kind.chart n).frm F) 0).c0∈periodicMap n
    rw [←chart_nextFrame,(kind.chart n).center]
    exact hMem _ (by simp)
  have hQ : (nextFrame G d).c0∈periodicMap n := by
    change (nextFrame ((kind.chart n).frm F) d).c0∈periodicMap n
    rw [←chart_nextFrame,(kind.chart n).center]
    exact hMem _ (by simp)
  have hB : (nextFrame (nextFrame G d) 0).c0∈periodicMap n := by
    change (nextFrame (nextFrame ((kind.chart n).frm F) d) 0).c0∈periodicMap n
    rw [←chart_nextFrame,←chart_nextFrame,(kind.chart n).center]
    exact hMem _ (by simp)
  have hgQ:=nextFrame_gram G D hG
  have hdQ:=nextFrame_det G D hD
  obtain ⟨a,ah,A0⟩:=framePose_exists (nextFrame_gram G (0:Fin 4) hG) (nextFrame_det G (0:Fin 4) hD) hA
  obtain ⟨q,qh,Q⟩:=framePose_exists hgQ hdQ hQ
  obtain ⟨b,bh,B⟩:=framePose_exists (nextFrame_gram _ (0:Fin 4) hgQ) (nextFrame_det _ (0:Fin 4) hdQ) hB
  have hStep : poseStep (timerInitialGeometry n) p h d=some (q,qh) := by
    by_cases hodd : d%2=1
    · apply framePose_lateral_fast P A0 D hodd Q B
      intro x hx
      change x∈sideContacts ((kind.chart n).frm F) d at hx
      unfold sideContacts at hx
      rw [chart_word_contacts] at hx
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
      have hY : y∈sideContacts F d:=hy
      have hw : y∈wordPoints F d := by
        unfold wordPoints
        apply List.mem_append.mpr
        exact Or.inr (by simpa [hodd,sideContacts] using hY)
      have H:=(Hsafe y hw).1
      simp only [hodd,if_true] at ho
      have HS:=List.all_eq_true.mp ho.2 y hY
      simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at HS
      refine ⟨(WindowKind.mem_iff hg H).mp (worldWireMap_mem HS.1),?_⟩
      change (kind.chart n).pt y=(nextFrame ((kind.chart n).frm F) 0).c0 ∨
        (kind.chart n).pt y≠(nextFrame ((kind.chart n).frm F) d).c0
      rw [←chart_nextFrame,←chart_nextFrame,(kind.chart n).center,(kind.chart n).center]
      rcases HS.2 with he|he
      · exact Or.inl (congrArg (kind.chart n).pt he)
      · exact Or.inr (fun e=>(he ((kind.chart n).inj _ _ e)))
    · exact framePose_axial_fast P A0 D hodd Q B
  refine ⟨q,qh,hd,hClear,hStep,?_⟩
  rw [chart_nextFrame]
  exact Q

theorem world_wire_run_path {n : Nat} (hn : 3≤n) {kind : WindowKind} (hg : kind.good n)
    {get : Nat→Seed} (hget : StockValid n get) {e eh v vh : Nat} (hgoal : GoalLabels n e eh v vh)
    {gi : Nat} (hclass : gi∈repClass kind) {F H : Frame} {p h : Nat} {ds : List Nat}
    (hG : gramValid ((kind.chart n).frm F)=true) (hD : det ((kind.chart n).frm F)=Phi.one)
    (P : FramePose n ((kind.chart n).frm F) p h)
    (hr : worldWireRun worldWireMap gi F ds=some H) :
    ∃ q qh,
      ActionPosePath (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v
        (p,h) (q,qh) ds.length ∧ FramePose n ((kind.chart n).frm H) q qh := by
  induction ds generalizing F p h with
  | nil=>
    have he:F=H:=Option.some.inj hr
    exact ⟨p,h,ActionPosePath.nil _,he ▸ P⟩
  | cons d ds ih=>
    unfold worldWireRun at hr
    split at hr
    · rename_i ha
      obtain ⟨q,qh,hd,hClear,hStep,Q⟩:=world_wire_action_step hn hg hget hgoal hclass hG hD P ha
      let D : Fin 4:=⟨d,hd⟩
      have hG' : gramValid ((kind.chart n).frm (nextFrame F d))=true := by
        rw [chart_nextFrame];exact nextFrame_gram _ D hG
      have hD' : det ((kind.chart n).frm (nextFrame F d))=Phi.one := by
        rw [chart_nextFrame];exact nextFrame_det _ D hD
      obtain ⟨b,bh,hP,B⟩:=ih hG' hD' Q hr
      exact ⟨b,bh,ActionPosePath.cons hClear hd hStep hP,B⟩
    · contradiction
end HyperbolicBugma.GlobalTransport

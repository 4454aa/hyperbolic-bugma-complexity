import TimerTransportBoard
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.Game HyperbolicBugma.LockCheck HyperbolicBugma.LocalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.CellList HyperbolicBugma.RemoteSettlement HyperbolicBugma.CarrierActions
open HyperbolicBugma.HaloTransport HyperbolicBugma.RoomTransport HyperbolicBugma.Segments

theorem project_safe_normalized_path {g : Geometry} {stock : Nat→Option Entity}
    {e eh v vh k : Nat} {s t : State} (P : HyperbolicBugma.Segments.Path (actualLiveAction g) s t k)
    (safe : ∀ x y,actualLiveAction g x y→
        ∀ p h,CleanCarrier g stock e eh v vh x p h→SafePose g stock e v p h)
    {p h : Nat} (hc : CleanCarrier g stock e eh v vh s p h) (hn : EmptyNormalized s) :
    ∃ q nh,SafePosePath g stock e v (p,h) (q,nh) k ∧
      CleanCarrier g stock e eh v vh t q nh ∧ EmptyNormalized t := by
  induction P generalizing p h with
  | nil=>exact ⟨p,h,SafePosePath.nil _,hc,hn⟩
  | @cons s u t k hu tail ih=>
    have hSu:=hu
    obtain ⟨⟨d,hd,ht⟩,hl⟩:=hu
    have hs:=safe s u hSu p h hc
    obtain ⟨q,nh,hp,hC,hN⟩:=project_clean_normalized_step hc hn hs hd ht hl
    obtain ⟨r,rh,hT,hR,hN'⟩:=ih hC hN
    exact ⟨r,rh,SafePosePath.cons hs hd hp hT,hR,hN'⟩

theorem timerBoard_transport_project {n p h a ah e eh v vh k : Nat}
    {get : Nat→Seed} {t : State} (hg : StockValid n get) (hG : GoalLabels n e eh v vh)
    (hf : CarryFree (fixedObjects n get (goalObjects e eh v vh)) p a)
    (C : Carrier (timerInitialGeometry n)
      (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) p h a ah)
    (P : HyperbolicBugma.Segments.Path (actualLiveAction (timerInitialGeometry n))
        (timerBoard n get p (timerCarry p h a ah) (goalObjects e eh v vh)) t k)
    (safe : ∀ x y,actualLiveAction (timerInitialGeometry n) x y→
        ∀ p h,CleanCarrier (timerInitialGeometry n)
          (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e eh v vh x p h→
          SafePose (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh))) e v p h) :
    ∃ q nh b bh,
      SafePosePath (timerInitialGeometry n) (inventoryAt (fixedObjects n get (goalObjects e eh v vh)))
        e v (p,h) (q,nh) k ∧
      t=timerBoard n get q (timerCarry q nh b bh) (goalObjects e eh v vh) ∧
      Carrier (timerInitialGeometry n) t q nh b bh ∧
      CarryFree (fixedObjects n get (goalObjects e eh v vh)) q b := by
  have hC:=timerBoard_clean_carrier hg hG hf C
  have hN:=timerBoard_normalized n get p (timerCarry p h a ah) (goalObjects e eh v vh)
  obtain ⟨q,nh,hP,hCt,hNt⟩:=project_safe_normalized_path P safe hC hN
  obtain ⟨b,bh,heq,hCb,hfb⟩:=clean_timerBoard_exact hg hCt hNt
  exact ⟨q,nh,b,bh,hP,heq,hCb,hfb⟩
end HyperbolicBugma.GlobalTransport

import PackedWideAt
import CanonicalLevelInput
namespace HyperbolicBugma.PackedLegalCenters
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.AllCenters HyperbolicBugma.CoefficientBound
open HyperbolicBugma.ActualRouteFrames HyperbolicBugma.PackedAtlasValidity
open HyperbolicBugma.ActualPackedAtlas HyperbolicBugma.FermiGridFamily HyperbolicBugma.FermiStrongGridScale
open HyperbolicBugma.GadgetSource HyperbolicBugma.HubPacking
open HyperbolicBugma.InputResolve HyperbolicBugma.CanonicalGaugeGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GlobalGeometry
set_option maxHeartbeats 100000

theorem valid_centers_legal (fs : Array Frame) (H : ∀ F∈fs.toList,frameValid F) :
    legalCenters (centerVector fs) := by
  intro i
  have hi:i.val<fs.size:=by simpa only [full_rows,atlas_row_size] using i.isLt
  have hF : fs[i.val]!∈fs.toList:=by
    rw [getElem!_pos fs i.val hi]
    exact Array.mem_toList.mpr (Array.getElem_mem hi)
  have h:=H _ hF
  obtain ⟨ds,hds⟩:=actual_center (of_decide_eq_true h.1).1 h.2.2
  exact ⟨ds,by rw [centers_entry]; exact hds.symm⟩

theorem packed_centers_legal {S : GridScale} (G : GridFamily S) {I : Instance} {w : Nat}
    (hI : Valid I) (B : Bandwidth I w) :
    legalCenters (centerVector (packedAtlas G hI B)) :=
  valid_centers_legal _ (fun _ h=>packed_frame_valid G hI B h)

end HyperbolicBugma.PackedLegalCenters

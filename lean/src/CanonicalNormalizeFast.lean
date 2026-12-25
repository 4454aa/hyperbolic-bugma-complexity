import CanonicalInputCenters
namespace HyperbolicBugma.CanonicalGaugeGeometry
open HyperbolicBugma.Physical HyperbolicBugma.RoomTransport HyperbolicBugma.RoomSweep
open HyperbolicBugma.LocalGeometry HyperbolicBugma.GlobalGeometry HyperbolicBugma.FullAtlasGeometry
open HyperbolicBugma.GramInverse HyperbolicBugma.ActualInputStep HyperbolicBugma.InputResolve
open HyperbolicBugma.CanonicalFrame HyperbolicBugma.DecimalKey HyperbolicBugma.FramePorts
open HyperbolicBugma.CoefficientBound
set_option maxHeartbeats 300000
set_option maxRecDepth 2000
/-- Normalize an already known physical frame locally, instead of resolving
its coordinate again by searching the ambient infinite tiling. -/
theorem prepared_fast (fs:Array Frame) (hv:legalCenters (centerVector fs))
    (hg:∀ p<fs.size,gramValid fs[p]! =true)
    (ho:∀ p<fs.size,det fs[p]! =Phi.one) :
    preparedArray fs=fs.map (canonicalNormalize decimalKey) := by
  apply Array.ext
  · simp only [prepared_size,Array.size_map]
  · intro i h1 h2
    have hi:i<fs.size:=by simpa only [Array.size_map] using h2
    have hp:i<(fullG fs).rows.size:=by simpa only [full_rows,atlas_row_size] using hi
    let j:Fin (fullG fs).rows.size:=⟨i,hp⟩
    obtain ⟨ds,hd⟩:=hv j
    have hc:fs[i]!.c0=(follow origin ds).c0:=(centers_entry fs j).symm.trans hd
    have hnorm:=HyperbolicBugma.InputResolve.prepared_entry (centerVector fs) j ds hd
    have hF:=follow_frame_valid origin ds origin_gram origin_det
    have hEq:=normalized_unique decimalKey decimalKey_injective fs[i]! (follow origin ds)
      (hg _ hi) hF.1 hc (ho _ hi) hF.2
    rw [←getElem!_pos (preparedArray fs) i h1,CanonicalGaugeGeometry.prepared_entry fs i hi]
    change (prepare (centerVector fs))[j] = (fs.map (canonicalNormalize decimalKey))[i]
    rw [hnorm,←hEq,Array.getElem_map,getElem!_pos fs i hi]

#print axioms prepared_fast
end HyperbolicBugma.CanonicalGaugeGeometry

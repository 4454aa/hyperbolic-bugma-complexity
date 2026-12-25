import RegionalSnapshot
namespace HyperbolicBugma.CarrierOverlay
open HyperbolicBugma.Game HyperbolicBugma.CellList HyperbolicBugma.WriteFrame
open HyperbolicBugma.RegionalSnapshot

def buildRoot (n p h v vh e eh a ah : Nat) (stock : List Object) : State :=
  let s : State := ⟨Array.replicate n default,p,0⟩
  let t := (stock++[(p,1,h),(v,103,vh)]).foldl install s
  write (write t e 11 eh) a 101 ah

theorem buildRoot_payload {n p h v vh e eh a ah q : Nat} (stock : List Object)
    (hq : q<n) (he : e≠q) (ha : a≠q) :
    mapEntity (fun _=>0) q (buildRoot n p h v vh e eh a ah stock).cells[q]! =
      carrierPayload stock p h v vh q := by
  let s : State := ⟨Array.replicate n default,p,0⟩
  let t := (stock++[(p,1,h),(v,103,vh)]).foldl install s
  have hsz : t.cells.size=n := by simp [t,install_size,fold_install_size,s]
  have hb : q<t.cells.size := hsz.symm ▸ hq
  have hb' : q<(write t e 11 eh).cells.size := by rw [write_size];exact hb
  change mapEntity (fun _=>0) q (write (write t e 11 eh) a 101 ah).cells[q]! = _
  rw [write_outside hb' ha,write_outside hb he]
  have hs:q<s.cells.size := by simpa [s] using hq
  unfold t
  rw [fold_install_read hs]
  have hbase : s.cells[q]! = default := by rw [getElem!_pos s.cells q hs];simp [s]
  rw [hbase]
  rfl

theorem buildRoot_player (n p h v vh e eh a ah : Nat) (stock : List Object) :
    (buildRoot n p h v vh e eh a ah stock).player=p := by
  simp [buildRoot,write,install_player,fold_install_player]

theorem buildRoot_status (n p h v vh e eh a ah : Nat) (stock : List Object) :
    (buildRoot n p h v vh e eh a ah stock).status=0 := by
  simp [buildRoot,write,install_status,fold_install_status]

end HyperbolicBugma.CarrierOverlay

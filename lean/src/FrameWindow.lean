import PeriodicFramePlacement
import WindowQueries
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.GlobalTransport

theorem frame_mem_center {n : Nat} {F : Frame} (h : F∈periodicFrames n) : F.c0∈periodicMap n := by
  rw [← periodic_centers]
  exact List.mem_map.mpr ⟨F,h,rfl⟩

theorem periodic_frame_unique {n : Nat} {F H : Frame}
    (hF : F∈periodicFrames n) (hH : H∈periodicFrames n) (hc : F.c0=H.c0) : F=H := by
  apply frame_unique (fs:=periodicFrames n) _ hF hH hc
  rw [periodic_centers]
  exact map_nodup n

theorem moved_add (j k : Nat) (F : Frame) : movedFrame j (movedFrame k F)=movedFrame (j+k) F := by
  induction j with
  | zero=>simp [movedFrame]
  | succ j ih=>simp only [movedFrame,ih,Nat.succ_add]

theorem compose_inverse_frame (F : Frame) : compose inverse (compose frame F)=F := by
  cases F
  simp only [compose,shift_inverse_l]

/-- Every ordered frame in a first window is literally retained in every
periodic atlas, not merely a frame with the same center. -/
theorem first_frame_window {F : Frame} (hF : F∈periodicFrames 4)
    (h : firstQuery F.c0) (n : Nat) : F∈periodicFrames n := by
  have hc := frame_mem_center hF
  rcases h with h|h
  · have hx := (first_zone (n:=4) h).mp hc
    have hx' : F.c0∈AFrames.map Frame.c0 := by rwa [frame_data_checked.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have heq := periodic_frame_unique hF (first_placed hH 4) he.symm
    rw [heq]
    exact first_placed hH n
  · have hx : F.c0∈M := (middle_zone (n:=4) (j:=0) h (by omega)).mp (by simpa [iterate] using hc)
    have hx' : F.c0∈MFrames.map Frame.c0 := by rwa [frame_data_checked.2.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have heq : F=H := periodic_frame_unique hF (middle_placed (n:=4) (j:=0) hH (by omega)) he.symm
    rw [heq]
    exact middle_placed (n:=n) (j:=0) hH (Nat.zero_le _)

/-- In a single middle slab the displacement may extend to the last
interior period; no second interior slab is required. -/
theorem single_frame_window {F : Frame} (hF : F∈periodicFrames 4)
    (h : middleZone F.c0) {n j : Nat} (hj : j≤n-3) : movedFrame j F∈periodicFrames n := by
  have hc := frame_mem_center hF
  have hx : F.c0∈M := (middle_zone (n:=4) (j:=0) h (by omega)).mp (by simpa [iterate] using hc)
  have hx' : F.c0∈MFrames.map Frame.c0 := by rwa [frame_data_checked.2.1]
  obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
  have heq : F=H := periodic_frame_unique hF (middle_placed (n:=4) (j:=0) hH (by omega)) he.symm
  rw [heq]
  exact middle_placed hH hj

/-- Two adjacent interior slabs in the four-layer periodic atlas move
literally by the same number of full periods, including their ordered
local tangent directions. -/
theorem middle_frame_window {F : Frame} (hF : F∈periodicFrames 4)
    (h : middleQuery F.c0) {n j : Nat} (hj : j+1≤n-3) : movedFrame j F∈periodicFrames n := by
  have hc := frame_mem_center hF
  rcases h with h|h
  · have hx : F.c0∈M := (middle_zone (n:=4) (j:=0) h (by omega)).mp (by simpa [iterate] using hc)
    have hx' : F.c0∈MFrames.map Frame.c0 := by rwa [frame_data_checked.2.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have heq : F=H := periodic_frame_unique hF (middle_placed (n:=4) (j:=0) hH (by omega)) he.symm
    rw [heq]
    exact middle_placed hH (by omega)
  · let y:=shift inverse F.c0
    have hy : shift frame y=F.c0 := shift_inverse_r _
    have hx : y∈M := (middle_zone (n:=4) (j:=1) h (by omega)).mp (by simpa [iterate,shift_inverse_r] using hc)
    have hx' : y∈MFrames.map Frame.c0 := by rwa [frame_data_checked.2.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have hh : (movedFrame 1 H).c0=F.c0 := by rw [moved_center,he]; exact hy
    have heq : F=movedFrame 1 H := periodic_frame_unique hF (middle_placed (n:=4) (j:=1) hH (by omega)) hh.symm
    rw [heq,moved_add]
    exact middle_placed hH hj

/-- The final two-slab window is normalized by the inverse period of the
four-layer reference, then moved to the final period of the new map. -/
theorem last_frame_window {F : Frame} (hF : F∈periodicFrames 4)
    (h : lastQuery F.c0) (n : Nat) : movedFrame (n-3) (compose inverse F)∈periodicFrames n := by
  have hc := frame_mem_center hF
  let y:=shift inverse F.c0
  have hy : shift frame y=F.c0 := shift_inverse_r _
  rcases h with h|h
  · have hx : y∈M := (middle_zone (n:=4) (j:=1) h (by omega)).mp (by simpa [iterate,shift_inverse_r] using hc)
    have hx' : y∈MFrames.map Frame.c0 := by rwa [frame_data_checked.2.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have hh : (movedFrame 1 H).c0=F.c0 := by rw [moved_center,he]; exact hy
    have heq : F=movedFrame 1 H := periodic_frame_unique hF (middle_placed (n:=4) (j:=1) hH (by omega)) hh.symm
    rw [heq,show movedFrame 1 H=compose frame H by rfl,compose_inverse_frame]
    exact middle_placed hH (Nat.le_refl _)
  · have hx : y∈Zbase := (last_zone (n:=4) h).mp (by simpa [iterate,shift_inverse_r] using hc)
    have hx' : y∈ZFrames.map Frame.c0 := by rwa [frame_data_checked.2.2.1]
    obtain ⟨H,hH,he⟩ := List.mem_map.mp hx'
    have hh : (movedFrame 1 H).c0=F.c0 := by rw [moved_center,he]; exact hy
    have heq : F=movedFrame 1 H := periodic_frame_unique hF (last_placed hH 4) hh.symm
    rw [heq,show movedFrame 1 H=compose frame H by rfl,compose_inverse_frame]
    exact last_placed hH n

end HyperbolicBugma.GlobalGeometry

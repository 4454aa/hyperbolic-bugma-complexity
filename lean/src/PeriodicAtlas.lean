import AtlasFrame
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.LocalGeometry HyperbolicBugma.Periodic
open HyperbolicBugma.RoomTransport

def getFrames (T : Atlas) (xs : List Vec) : List Frame :=
  xs.filterMap fun x=>(T.index.get? x).map (fun i=>T.frames[i]!)

def AFrames : List Frame := (templateAtlas.map (fun T=>getFrames T A)).getD []
def MFrames : List Frame := (templateAtlas.map (fun T=>getFrames T M)).getD []
def ZFrames : List Frame := (templateAtlas.map fun T=>
  (getFrames T (Zbase.map (shift frame))).map (compose inverse)).getD []

set_option maxHeartbeats 0 in
theorem frame_data_checked :
    AFrames.map Frame.c0=A ∧ MFrames.map Frame.c0=M ∧ ZFrames.map Frame.c0=Zbase ∧
    AFrames.all gramValid=true ∧ MFrames.all gramValid=true ∧ ZFrames.all gramValid=true := by native_decide

theorem compose_gram {F H : Frame} (hf : gramValid F=true) (hh : gramValid H=true) :
    gramValid (compose F H)=true := by
  have ht : dot H.c0 H.c0=Phi.one ∧ dot H.c1 H.c1=⟨0,-1⟩ ∧
    dot H.c2 H.c2=⟨0,-1⟩ ∧ dot H.c0 H.c1=Phi.zero ∧ dot H.c0 H.c2=Phi.zero ∧ dot H.c1 H.c2=Phi.zero := of_decide_eq_true hh
  simp only [gramValid,compose,dot_shift F _ _ hf]
  exact of_eq_true (by simpa using ht)

def tailFrames : Nat→List Frame
  | 0=>MFrames++ZFrames
  | k+1=>MFrames++(tailFrames k).map (compose frame)

def periodicFrames (n : Nat) : List Frame := AFrames++tailFrames (n-3)

theorem tail_centers (k : Nat) : (tailFrames k).map Frame.c0=tailSlabs k := by
  induction k with
  | zero => simp [tailFrames,tailSlabs,frame_data_checked.2.1,frame_data_checked.2.2.1]
  | succ k ih =>
    simp only [tailFrames,tailSlabs,List.map_append,List.map_map,frame_data_checked.2.1]
    rw [← ih,List.map_map]
    rfl

theorem periodic_centers (n : Nat) : (periodicFrames n).map Frame.c0=periodicMap n := by
  simp [periodicFrames,periodicMap,frame_data_checked.1,tail_centers]

theorem tail_gram (k : Nat) : (tailFrames k).all gramValid=true := by
  induction k with
  | zero => simp [tailFrames,frame_data_checked.2.2.2.2.1,frame_data_checked.2.2.2.2.2]
  | succ k ih =>
    simp only [tailFrames,List.all_append,Bool.and_eq_true,frame_data_checked.2.2.2.2.1,true_and]
    apply List.all_eq_true.mpr
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact compose_gram frame_gram (List.all_eq_true.mp ih g hg)

theorem periodic_gram (n : Nat) : (periodicFrames n).all gramValid=true := by
  simp [periodicFrames,frame_data_checked.2.2.2.1,tail_gram]

def periodicAtlas (n : Nat) : Atlas := fromFrames (periodicFrames n).toArray

theorem periodic_atlas_points (n : Nat) : (periodicAtlas n).points.toList=periodicMap n := by
  simp [periodicAtlas,fromFrames,periodic_centers]

theorem periodic_atlas_unique (n : Nat) : (periodicAtlas n).points.toList.Nodup := by
  rw [periodic_atlas_points]
  exact map_nodup n

theorem periodic_atlas_index (n : Nat) (x : Vec) :
    ((periodicAtlas n).index.get? x).isSome=true ↔ x∈periodicMap n := by
  rw [← periodic_atlas_points]
  exact index_present

end HyperbolicBugma.GlobalGeometry

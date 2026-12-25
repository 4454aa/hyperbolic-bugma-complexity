import Std

namespace HyperbolicBugma.BandwidthBlocks

/-- The minimum positions of the devices are strictly increasing, since
   their location sets in the original ordering are disjoint. -/
def increasing (f : Nat → Nat) : Prop := ∀ i, f i < f (i+1)

theorem minimum_gap (f : Nat→Nat) (hf : increasing f) (i k : Nat) :
    f i+k≤f (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hf (i+k)
    rw [show i+(k+1)=i+k+1 from by omega]
    omega

theorem index_gap (f : Nat→Nat) (hf : increasing f) {i j d : Nat}
    (hi : i≤j) (hspan : f j≤f i+d) : j≤i+d := by
  have h := minimum_gap f hf i (j-i)
  rw [show i+(j-i)=j from by omega] at h
  omega

/-- Consecutive blocks: each device, its at most four private hubs,
    and possibly its start and goal use at most seven slots. -/
def begin (size : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => begin size n+size n

theorem begin_step (size : Nat→Nat) (i : Nat) :
    begin size (i+1)=begin size i+size i := rfl

theorem begin_gap (size : Nat→Nat) (hs : ∀ i, size i≤7)
    (i k : Nat) : begin size i≤begin size (i+k) ∧
      begin size (i+k)≤begin size i+7*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := begin_step size (i+k)
    have hs' := hs (i+k)
    rw [show i+(k+1)=i+k+1 from by omega,h]
    omega

theorem begin_count (size : Nat→Nat) (hs : ∀ i, size i≤7) (n : Nat) :
    begin size n≤7*n := by
  have h := (begin_gap size hs 0 n).2
  simpa [begin] using h

/-- Since the ports of each source device form a clique, their positions
   lie within w of the device minimum.  A matching edge of width w then
   bounds the corresponding device-minimum gap by 2w (hence also 3w). -/
theorem matching_minimum_span {w lo hi p q : Nat}
    (hp : lo≤p ∧ p≤lo+w) (hq : hi≤q ∧ q≤hi+w)
    (hm : p≤q+w ∧ q≤p+w) : lo≤hi+2*w ∧ hi≤lo+2*w := by omega

theorem expanded_span_ordered (minPos size : Nat→Nat) (hf : increasing minPos)
    (hs : ∀ i, size i≤7) {w i j p q u v : Nat}
    (hi : i≤j) (hp : minPos i≤p ∧ p≤minPos i+w)
    (hq : minPos j≤q ∧ q≤minPos j+w)
    (hm : p≤q+w ∧ q≤p+w)
    (hu : u<size i) (hv : v<size j) :
    begin size i+u≤begin size j+v+7*(3*w+1) ∧
    begin size j+v≤begin size i+u+7*(3*w+1) := by
  have hm' := (matching_minimum_span hp hq hm).2
  have hi' := index_gap minPos hf hi hm'
  have h := begin_gap size hs i (j-i)
  rw [show i+(j-i)=j from by omega] at h
  have hu' := hs i
  have hv' := hs j
  omega

/-- Uniform span for every matching edge after private-hub expansion. -/
theorem expanded_span (minPos size : Nat→Nat) (hf : increasing minPos)
    (hs : ∀ i, size i≤7) {w i j p q u v : Nat}
    (hp : minPos i≤p ∧ p≤minPos i+w)
    (hq : minPos j≤q ∧ q≤minPos j+w)
    (hm : p≤q+w ∧ q≤p+w)
    (hu : u<size i) (hv : v<size j) :
    begin size i+u≤begin size j+v+7*(3*w+1) ∧
    begin size j+v≤begin size i+u+7*(3*w+1) := by
  by_cases h : i≤j
  · exact expanded_span_ordered minPos size hf hs h hp hq hm hu hv
  · have h' : j≤i := by omega
    have hh := expanded_span_ordered minPos size hf hs h' hq hp ⟨hm.2,hm.1⟩ hv hu
    exact ⟨hh.2,hh.1⟩

/-- Fixed private-hub and start/goal edges stay inside one device block. -/
theorem internal_span (size : Nat→Nat) (hs : ∀ i, size i≤7)
    {w i u v : Nat} (hu : u<size i) (hv : v<size i) :
    begin size i+u≤begin size i+v+7*(3*w+1) ∧
    begin size i+v≤begin size i+u+7*(3*w+1) := by
  have h := hs i
  omega

/-- The block expansion produces distinct block identifiers whenever the
    two devices differ and every device uses a positive number of slots. -/
theorem distinct_blocks (size : Nat→Nat) {i j u v : Nat}
    (hi : i<j) (hu : u<size i) :
    begin size i+u<begin size j+v := by
  have monotone (a k : Nat) : begin size a≤begin size (a+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show a+(k+1)=a+k+1 from by omega,begin_step]
      omega
  have hh := monotone (i+1) (j-(i+1))
  rw [show i+1+(j-(i+1))=j from by omega,begin_step] at hh
  omega

end HyperbolicBugma.BandwidthBlocks

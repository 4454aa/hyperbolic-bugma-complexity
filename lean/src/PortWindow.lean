import PeriodicPorts
import AtlasReindex
namespace HyperbolicBugma.GlobalGeometry
open HyperbolicBugma.Physical HyperbolicBugma.Periodic HyperbolicBugma.GlobalTransport

theorem iterate_inj (j : Nat) {x y : Vec} (h : iterate frame j x=iterate frame j y) : x=y := by
  induction j with
  | zero=>exact h
  | succ j ih=>exact ih (shift_injective h)

theorem portBase_inj {i j : Nat} (hi : i<8) (hj : j<8) (h : portBase false i=portBase false j) : i=j := by
  have h1 : ((List.range 8).map (portBase false))[i]?=some (portBase false i) := by
    rw [List.getElem?_map]
    simp [List.getElem?_range,hi]
  have h2 : ((List.range 8).map (portBase false))[j]?=some (portBase false j) := by
    rw [List.getElem?_map]
    simp [List.getElem?_range,hj]
  rw [← h] at h2
  exact list_index_unique port_bases_nodup h1 h2

theorem portPoint_inj {l l' k k' : Nat} (hk : k<8) (hk' : k'<8)
    (h : portPoint false l k=portPoint false l' k') : l=l' ∧ k=k' := by
  have hsmall {a b c e : Nat} (hc : c<8) (he : e<8) (hab : a<b)
      (hh : portPoint false a c=portPoint false b e) : False := by
    have hd : b=a+(b-a) := by omega
    have hp : portPoint false 0 c=portPoint false (b-a) e := by
      apply iterate_inj a
      rw [← port_point_add,← port_point_add]
      simpa [← hd] using hh
    have hpos := port_later_positive (l:=b-a) (by omega) he false
    rw [← hp] at hpos
    exact pos_not_nonpos hpos (port_first_zone hc false)
  by_cases hl : l=l'
  · subst l'
    exact ⟨rfl,portBase_inj hk hk' (iterate_inj l h)⟩
  · by_cases hl' : l<l'
    · exact False.elim (hsmall hk hk' hl' h)
    · exact False.elim (hsmall hk' hk (by omega) h.symm)

theorem ports_mem_iff {front : Bool} {n : Nat} {x : Vec} :
    x∈portsN front n ↔ ∃ l<n,∃ k<8,x=portPoint front l k := by
  unfold portsN
  rw [List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨i/8,by have h:=List.mem_range.mp hi; omega,i%8,by omega,rfl⟩
  · rintro ⟨l,hl,k,hk,rfl⟩
    refine ⟨8*l+k,List.mem_range.mpr (by omega),?_⟩
    rw [show (8*l+k)/8=l by omega,show (8*l+k)%8=k by omega]

/-- The first reference layers belonging to each transport window. -/
def WindowKind.allowedLayer (kind : WindowKind) (l : Nat) : Prop := match kind with
  | .first=>l≤1
  | .middle _=>l=1∨l=2
  | .single _=>l=1
  | .last=>l=2∨l=3

def WindowKind.layerImage (kind : WindowKind) (n l : Nat) : Nat := match kind with
  | .first=>l
  | .middle j=>j+l
  | .single j=>j+l
  | .last=>(n-3)+(l-1)

theorem WindowKind.allowed_reference {kind : WindowKind} {l k : Nat} (hl : l<4) (hk : k<8)
    {front : Bool} (hx : kind.query (portPoint front l k)) : kind.allowedLayer l := by
  cases kind with
  | first=>exact port_first_query_only hk hx
  | middle j=>exact port_middle_query_only hk hx
  | single j=>exact port_middle_only hk hx
  | last=>
    have h:=port_last_query_only hk hx
    change l=2∨l=3
    omega

theorem WindowKind.layerImage_lt {kind : WindowKind} {n l : Nat} (hn : 3≤n)
    (hg : kind.good n) (hl : kind.allowedLayer l) : kind.layerImage n l<n := by
  cases kind <;> simp only [WindowKind.good,WindowKind.allowedLayer,WindowKind.layerImage] at * <;> omega

theorem WindowKind.port_image {kind : WindowKind} {n l k : Nat} (hl : kind.allowedLayer l) (front : Bool) :
    (kind.chart n).pt (portPoint front l k)=portPoint front (kind.layerImage n l) k := by
  cases kind with
  | first=>rfl
  | middle j=>
    change (chartPower j).pt (portPoint front l k)=portPoint front (j+l) k
    rw [chartPower_pt,port_point_add]
  | single j=>
    change (chartPower j).pt (portPoint front l k)=portPoint front (j+l) k
    rw [chartPower_pt,port_point_add]
  | last=>
    change (chartPower (n-3)).pt (shift inverse (portPoint front l k))=portPoint front ((n-3)+(l-1)) k
    rw [chartPower_pt,port_point_add]
    have h : l=(l-1)+1 := by simp only [WindowKind.allowedLayer] at hl; omega
    congr 1
    calc
      shift inverse (portPoint front l k)=shift inverse (portPoint front ((l-1)+1) k) := congrArg (fun i=>shift inverse (portPoint front i k)) h
      _=portPoint front (l-1) k:=port_point_inverse _ _ _

/-- A query in either middle slab has a strictly positive forward seam
coordinate after every additional full shift. -/
theorem middle_query_grows {x : Vec} (h : middleQuery x) : ∀ t,strictPos (forward seam0.v (iterate frame t x)) := by
  intro t
  rcases h with h|h
  · exact zone_growth h.1 t
  · let y:=shift inverse x
    have hh : x=shift frame y := (shift_inverse_r x).symm
    rw [hh,iterate_shift,← iterate]
    exact zone_growth h.1 (t+1)

/-- If a moved query with a uniformly positive forward coordinate lands
on a port, its layer index can be cancelled without inventing a negative
period: earlier layers are separated by the first seam. -/
theorem cancel_iterate_port {x : Vec} {l j k : Nat} (hk : k<8) {front : Bool}
    (hg : ∀ t,strictPos (forward seam0.v (iterate frame t x)))
    (he : iterate frame j x=portPoint front l k) :
    ∃ r, l=j+r ∧ x=portPoint front r k := by
  by_cases h : j≤l
  · refine ⟨l-j,by omega,?_⟩
    apply iterate_inj j
    rw [← port_point_add]
    have hh : j+(l-j)=l := by omega
    rw [hh]
    exact he
  · have hh : j=l+(j-l) := by omega
    rw [hh,iterate_add] at he
    have he' : iterate frame (j-l) x=portPoint front 0 k := by
      apply iterate_inj l
      simpa [← port_point_add] using he
    have hpos:=hg (j-l)
    rw [he'] at hpos
    exact False.elim (pos_not_nonpos hpos (port_first_zone hk front))

/-- Reflection of cut membership: a local query cannot become a new cut
from another period. Every physical port hit pulls back to one of the
allowed reference ports, with the correct layer and local label. -/
theorem WindowKind.port_reflect {kind : WindowKind} {n l k : Nat} {x : Vec} {front : Bool}
    (hl : l<n) (hk : k<8) (hx : kind.query x)
    (he : (kind.chart n).pt x=portPoint front l k) :
    ∃ r, r<4 ∧ kind.allowedLayer r ∧ kind.layerImage n r=l ∧ x=portPoint front r k := by
  cases kind with
  | first=>
    change x=portPoint front l k at he
    subst x
    have h:=port_first_query_only hk hx
    exact ⟨l,by omega,h,rfl,rfl⟩
  | middle j=>
    change (chartPower j).pt x=portPoint front l k at he
    rw [chartPower_pt] at he
    obtain ⟨r,hr,hr'⟩ := cancel_iterate_port hk (middle_query_grows hx) he
    rw [hr'] at hx
    have ha:=port_middle_query_only hk hx
    exact ⟨r,by omega,ha,hr.symm,hr'⟩
  | single j=>
    change (chartPower j).pt x=portPoint front l k at he
    rw [chartPower_pt] at he
    obtain ⟨r,hr,hr'⟩ := cancel_iterate_port hk (zone_growth hx.1) he
    rw [hr'] at hx
    have ha:=port_middle_only hk hx
    exact ⟨r,by omega,ha,hr.symm,hr'⟩
  | last=>
    let y:=shift inverse x
    change (chartPower (n-3)).pt y=portPoint front l k at he
    rw [chartPower_pt] at he
    have hg : grows y := by rcases hx with h|h; exact h.1; exact h.1
    obtain ⟨r,hr,hr'⟩ := cancel_iterate_port hk (zone_growth hg) he
    have hx' : middleZone y ∨ lastZone y := hx
    rw [hr'] at hx'
    have hmin : 1≤r := by rcases hx' with h|h; have h' := port_middle_only hk h; omega; have h' := port_last_only hk h; omega
    have hmax : r≤2 := by omega
    have hre : x=portPoint front (r+1) k := by
      rw [port_point_succ,← hr']
      exact (shift_inverse_r x).symm
    refine ⟨r+1,by omega,?_,?_,hre⟩
    · change r+1=2∨r+1=3; omega
    · change (n-3)+(r+1-1)=l; omega

theorem WindowKind.cut_mem_iff {kind : WindowKind} {n : Nat} (hn : 3≤n) (hg : kind.good n)
    {x : Vec} (hx : kind.query x) : x∈portsN false 4 ↔ (kind.chart n).pt x∈portsN false n := by
  constructor
  · intro h
    obtain ⟨l,hl,k,hk,rfl⟩ := ports_mem_iff.mp h
    have ha := kind.allowed_reference hl hk hx
    exact ports_mem_iff.mpr ⟨kind.layerImage n l,kind.layerImage_lt hn hg ha,k,hk,kind.port_image ha false⟩
  · intro h
    obtain ⟨l,hl,k,hk,he⟩ := ports_mem_iff.mp h
    obtain ⟨r,hr,_,_,he'⟩ := kind.port_reflect hl hk hx he
    exact ports_mem_iff.mpr ⟨r,hr,k,hk,he'⟩

end HyperbolicBugma.GlobalGeometry

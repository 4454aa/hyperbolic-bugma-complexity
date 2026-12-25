import TransportAudit
namespace HyperbolicBugma.GlobalTransport
open HyperbolicBugma.FastDistances HyperbolicBugma.GlobalGeometry
set_option maxHeartbeats 1000000
theorem moveChoices_live {A : Atlas} {goal p h d code winId : Nat}
    (hd : d<4) (hs : fastStep A p h d=some code) :
    (d,code)∈moveChoices A goal p h winId := by
  unfold moveChoices
  refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,?_⟩
  simp [hs]

theorem moveChoices_win {A : Atlas} {goal p h d winId : Nat}
    (hd : d<4) (hl : A.rows[p]!.links[(h+d)%4]! = some goal) :
    (d,winId)∈moveChoices A goal p h winId := by
  unfold moveChoices
  refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr hd,?_⟩
  simp [hl]

theorem next_root_move {U : Network} {root d z : Nat}
    (hd : d=(if root%2=0 then 2 else 0)) (hm : (d,z)∈U.base[U.ports[root]!]!) : z∈next U root (special U) := by
  unfold next
  simp only [beq_self_eq_true,if_true]
  apply List.mem_map.mpr
  exact ⟨(d,z),List.mem_filter.mpr ⟨hm,by simp [hd]⟩,rfl⟩

theorem next_ordinary_move {U : Network} {root u d z : Nat}
    (hu : u<special U) (hc : U.cut[u/4]!.isSome=false)
    (hne : z≠U.ports[root]!) (hm : (d,z)∈U.base[u]!) : z∈next U root u := by
  unfold next
  have hsp : (u==special U)=false := by simp;omega
  simp only [hsp,Bool.false_eq_true,if_false,show ¬u≥special U by omega,decide_false,hc,Bool.false_or]
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(d,z),hm,rfl⟩,bne_iff_ne.mpr hne⟩

theorem walk_snoc_edge {U : Network} {root u v i : Nat}
    (w : Walk (next U root) (special U) u i) (he : v∈next U root u) :
    Walk (next U root) (special U) v (i+1) := by
  exact walk_append w (Walk.cons he (Walk.nil v))
end HyperbolicBugma.GlobalTransport

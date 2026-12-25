import InputResolve
import RayPaths
namespace HyperbolicBugma.InputResolve
open HyperbolicBugma.Physical HyperbolicBugma.FullState HyperbolicBugma.FullGeometry
open HyperbolicBugma.FullRules HyperbolicBugma.RayPaths
theorem prepared_ray_correct {n : Nat} (I : LevelInput n) (hv : legalCenters I.centers)
    (extra : Nat) (p : Fin n) (h : Facing) :
    rayAux (build (prepare I.centers) (floorOf I)) (n+extra) p h=
    ray (build (prepare I.centers) (floorOf I)) p h :=
  ray_unbounded_agreement _ _ (prepared_good I.centers hv) extra p h

end HyperbolicBugma.InputResolve

import Std

namespace HyperbolicBugma.Physical

/-- Exact arithmetic in Z[phi], phi^2=phi+1. -/
structure Phi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def Phi.add (x y : Phi) : Phi := ⟨x.a+y.a,x.b+y.b⟩
def Phi.sub (x y : Phi) : Phi := ⟨x.a-y.a,x.b-y.b⟩
def Phi.mul (x y : Phi) : Phi := ⟨x.a*y.a+x.b*y.b,x.a*y.b+x.b*y.a+x.b*y.b⟩
def Phi.zero : Phi := ⟨0,0⟩
def Phi.one : Phi := ⟨1,0⟩
def phi : Phi := ⟨0,1⟩

/-- Twice a+b*phi is (2a+b)+b*sqrt(5). The comparison reduces to integer squares. -/
def Phi.positive (x : Phi) : Bool :=
  let A := 2*x.a+x.b
  let B := x.b
  if 0 ≤ A then
    if 0 ≤ B then decide (0 < A ∨ 0 < B)
    else decide (5*B*B < A*A)
  else if 0 < B then decide (A*A < 5*B*B) else false

structure Vec where
  k : Phi
  x : Phi
  y : Phi
  deriving DecidableEq, Repr

def dot (u v : Vec) : Phi :=
  (u.k.mul v.k).sub (phi.mul ((u.x.mul v.x).add (u.y.mul v.y)))

def Vec.add (a b : Vec) : Vec := ⟨a.k.add b.k,a.x.add b.x,a.y.add b.y⟩
def Vec.scale (a : Phi) (b : Vec) : Vec := ⟨a.mul b.k,a.mul b.x,a.mul b.y⟩
def forward (v x : Vec) : Phi := Phi.zero.sub (dot v x)

structure Frame where
  c0 : Vec
  c1 : Vec
  c2 : Vec
  deriving DecidableEq, Repr

def shift (F : Frame) (v : Vec) : Vec :=
  ((Vec.scale v.k F.c0).add (Vec.scale v.x F.c1)).add (Vec.scale v.y F.c2)

def gramValid (F : Frame) : Bool :=
  decide (dot F.c0 F.c0 = Phi.one ∧ dot F.c1 F.c1 = ⟨0,-1⟩ ∧
    dot F.c2 F.c2 = ⟨0,-1⟩ ∧ dot F.c0 F.c1 = Phi.zero ∧
    dot F.c0 F.c2 = Phi.zero ∧ dot F.c1 F.c2 = Phi.zero)

structure Seam where
  v : Vec
  c : Vec
  deriving DecidableEq, Repr

def seamValid (s : Seam) : Bool := decide (dot s.v s.v = ⟨0,-1⟩ ∧ dot s.v s.c = Phi.zero)

def adjacentValid (F : Frame) (s t : Seam) : Bool :=
  decide (shift F s.v = t.v ∧ shift F s.c = t.c) &&
  ((forward s.v t.v).sub phi).positive && (forward s.v t.c).positive && (dot t.v s.c).positive

/-- Exact frozen frame and seam coordinates copied as integers from periodic.json.
They are checked below; not used as axioms. -/
def frame : Frame := ⟨⟨⟨81605796613375502587778604545, 132040952599452625057609344448⟩, ⟨1838848389091679828406386232, 2975319193708329343984695072⟩, ⟨64128150746498316452313114408, 103761527543511217874308417232⟩⟩,
  ⟨⟨92791123879355905765417129168, 150139192291099852833212679576⟩, ⟨2090890791446466889798285540, 3383132367324551342874393184⟩, ⟨72917898323622536003095117401, 117983637875830242830551991584⟩⟩,
  ⟨⟨46530790361580067366754873632, 75288400328432558357775583560⟩, ⟨1048492539138206936850392999, 1696496565276298206681993056⟩, ⟨36565215493185190361448157284, 59163761473937887104903238432⟩⟩⟩

def seam0 : Seam := ⟨⟨⟨3574, 5782⟩, ⟨81, 130⟩, ⟨2808, 4544⟩⟩,
  ⟨⟨2809, 4546⟩, ⟨64, 102⟩, ⟨2208, 3572⟩⟩⟩

def seam1 : Seam := ⟨⟨⟨1554923031486024307910714334904950, 2515918314834410247859741256433982⟩, ⟨35037556525010163596130143529788, 56691957340212099875761005104248⟩, ⟨1221902642955075975273667543833497, 1977080007244640182074621850266562⟩⟩,
  ⟨⟨1222411833837584270438705715066793, 1977903895399300157963135398251666⟩, ⟨27544979949260370064501988040152, 44568713777337632783670962114964⟩, ⟨960605908009621327500859892726152, 1554293008953522160477374695373382⟩⟩⟩

def seam2 : Seam := ⟨⟨⟨676565129330828021668594216510702771829978224707041645963896742, 1094705374860248140202643853569831660906068859604358730035775350⟩, ⟨15245249109934970743522914392024990967953393968343073561177231, 24667331226833864899941503773226512203100023894189103499453214⟩, ⟨531664077848609528363803311067425349914234541015560500620640176, 860250548556420288387398466170729955863081257368558682262266448⟩⟩,
  ⟨⟨531885632734801591020305501086570763795014506591520733635777337, 860609031892652660529194560155550065558966804530464719388292834⟩, ⟨11985141736550261910085355722296265216431214047503580124836624, 19392366689723261684060722446473598853263679460166355997934986⟩, ⟨417970823782430011788815328226103061595752901453761618196418176, 676290999185764643759815345781067707321240529078143371652426700⟩⟩⟩

theorem frame_gram : gramValid frame = true := by native_decide
 theorem seam0_valid : seamValid seam0 = true := by native_decide
 theorem seam1_valid : seamValid seam1 = true := by native_decide
 theorem seam2_valid : seamValid seam2 = true := by native_decide
 theorem seam01_adjacent : adjacentValid frame seam0 seam1 = true := by native_decide
 theorem seam12_adjacent : adjacentValid frame seam1 seam2 = true := by native_decide
 theorem margin_value : phi.mul ⟨3,4⟩ = ⟨4,7⟩ := by decide

/-- A directed weighted edge of the finite port graph. -/
structure Edge where
  src : Nat
  dst : Nat
  cost : Nat
  deriving DecidableEq, Repr

inductive Walk (edges : List Edge) : Nat → Nat → Nat → Prop where
  | nil (s) : Walk edges s s 0
  | cons {s t u k w} : (⟨s,t,w⟩ : Edge) ∈ edges → Walk edges t u k → Walk edges s u (w+k)

/-- The shortest-distance lower certificate is a potential satisfying all edge inequalities. -/
def potentialValid (edges : List Edge) (d : List Nat) : Bool :=
  edges.all (fun e => decide (d[e.dst]! ≤ d[e.src]! + e.cost))

theorem potential_bound {edges : List Edge} {d : List Nat} (h : potentialValid edges d = true)
    {s t k : Nat} (walk : Walk edges s t k) : d[t]! ≤ d[s]! + k := by
  induction walk with
  | nil => simp
  | @cons s t u k w he _ ih =>
    have hb := List.all_eq_true.mp (show edges.all _ = true from h) _ he
    have hb' : d[t]! ≤ d[s]! + w := of_decide_eq_true hb
    omega

theorem direct_is_shortest {edges : List Edge} {d : List Nat} {s t k : Nat}
    (h : potentialValid edges d = true) (hs : d[s]! = 0) (ht : d[t]! = k)
    (he : (⟨s,t,k⟩ : Edge) ∈ edges) : Walk edges s t k ∧ ∀ l, Walk edges s t l → k ≤ l := by
  constructor
  · simpa using (Walk.cons he (Walk.nil t))
  · intro l hl
    have hb := potential_bound h hl
    omega


/-- X group: physical port numbers [2, 6]; local indices 2i (normal), 2i+1 (reverse). -/
def edgesX : List Edge := [⟨0,1,16⟩, ⟨0,3,1442⟩, ⟨0,2,1454⟩, ⟨1,0,16⟩, ⟨1,3,1438⟩, ⟨1,2,1450⟩, ⟨2,3,18⟩, ⟨2,1,1450⟩, ⟨2,0,1454⟩, ⟨3,2,18⟩, ⟨3,1,1438⟩, ⟨3,0,1442⟩]
def dX0 : List Nat := [0, 16, 1454, 1442]
theorem potentialX0 : potentialValid edgesX dX0 = true := by decide
theorem shortestX01 : Walk edgesX 0 2 1454 ∧ ∀ l, Walk edgesX 0 2 l → 1454 ≤ l :=
  direct_is_shortest potentialX0 (by decide) (by decide) (by decide)
def dX1 : List Nat := [1454, 1450, 0, 18]
theorem potentialX1 : potentialValid edgesX dX1 = true := by decide
theorem shortestX10 : Walk edgesX 2 0 1454 ∧ ∀ l, Walk edgesX 2 0 l → 1454 ≤ l :=
  direct_is_shortest potentialX1 (by decide) (by decide) (by decide)

/-- C group: physical port numbers [3, 7, 9]; local indices 2i (normal), 2i+1 (reverse). -/
def edgesC : List Edge := [⟨0,3,8⟩, ⟨0,1,16⟩, ⟨0,2,18⟩, ⟨0,4,19⟩, ⟨0,5,21⟩, ⟨1,2,8⟩, ⟨1,0,16⟩, ⟨1,3,16⟩, ⟨1,4,17⟩, ⟨1,5,27⟩, ⟨2,1,8⟩, ⟨2,0,18⟩, ⟨2,3,18⟩, ⟨2,4,19⟩, ⟨2,5,29⟩, ⟨3,0,8⟩, ⟨3,1,16⟩, ⟨3,2,18⟩, ⟨3,4,19⟩, ⟨3,5,21⟩, ⟨4,1,17⟩, ⟨4,5,18⟩, ⟨4,0,19⟩, ⟨4,3,19⟩, ⟨4,2,19⟩, ⟨5,4,18⟩, ⟨5,0,21⟩, ⟨5,3,21⟩, ⟨5,1,27⟩, ⟨5,2,29⟩]
def dC0 : List Nat := [0, 16, 18, 8, 19, 21]
theorem potentialC0 : potentialValid edgesC dC0 = true := by decide
theorem shortestC01 : Walk edgesC 0 2 18 ∧ ∀ l, Walk edgesC 0 2 l → 18 ≤ l :=
  direct_is_shortest potentialC0 (by decide) (by decide) (by decide)
theorem shortestC02 : Walk edgesC 0 4 19 ∧ ∀ l, Walk edgesC 0 4 l → 19 ≤ l :=
  direct_is_shortest potentialC0 (by decide) (by decide) (by decide)
def dC1 : List Nat := [18, 8, 0, 18, 19, 29]
theorem potentialC1 : potentialValid edgesC dC1 = true := by decide
theorem shortestC10 : Walk edgesC 2 0 18 ∧ ∀ l, Walk edgesC 2 0 l → 18 ≤ l :=
  direct_is_shortest potentialC1 (by decide) (by decide) (by decide)
theorem shortestC12 : Walk edgesC 2 4 19 ∧ ∀ l, Walk edgesC 2 4 l → 19 ≤ l :=
  direct_is_shortest potentialC1 (by decide) (by decide) (by decide)
def dC2 : List Nat := [19, 17, 19, 19, 0, 18]
theorem potentialC2 : potentialValid edgesC dC2 = true := by decide
theorem shortestC20 : Walk edgesC 4 0 19 ∧ ∀ l, Walk edgesC 4 0 l → 19 ≤ l :=
  direct_is_shortest potentialC2 (by decide) (by decide) (by decide)
theorem shortestC21 : Walk edgesC 4 2 19 ∧ ∀ l, Walk edgesC 4 2 l → 19 ≤ l :=
  direct_is_shortest potentialC2 (by decide) (by decide) (by decide)

/-- D group: physical port numbers [0, 4, 13]; local indices 2i (normal), 2i+1 (reverse). -/
def edgesD : List Edge := [⟨0,1,16⟩, ⟨0,3,1808⟩, ⟨0,2,1820⟩, ⟨0,5,9243⟩, ⟨0,4,9247⟩, ⟨1,0,16⟩, ⟨1,3,1810⟩, ⟨1,2,1822⟩, ⟨1,5,9245⟩, ⟨1,4,9249⟩, ⟨2,3,18⟩, ⟨2,0,1820⟩, ⟨2,1,1822⟩, ⟨2,5,9239⟩, ⟨2,4,9243⟩, ⟨3,2,18⟩, ⟨3,0,1808⟩, ⟨3,1,1810⟩, ⟨3,5,9227⟩, ⟨3,4,9231⟩, ⟨4,5,16⟩, ⟨4,3,9231⟩, ⟨4,2,9243⟩, ⟨4,0,9247⟩, ⟨4,1,9249⟩, ⟨5,4,16⟩, ⟨5,3,9227⟩, ⟨5,2,9239⟩, ⟨5,0,9243⟩, ⟨5,1,9245⟩]
def dD0 : List Nat := [0, 16, 1820, 1808, 9247, 9243]
theorem potentialD0 : potentialValid edgesD dD0 = true := by decide
theorem shortestD01 : Walk edgesD 0 2 1820 ∧ ∀ l, Walk edgesD 0 2 l → 1820 ≤ l :=
  direct_is_shortest potentialD0 (by decide) (by decide) (by decide)
theorem shortestD02 : Walk edgesD 0 4 9247 ∧ ∀ l, Walk edgesD 0 4 l → 9247 ≤ l :=
  direct_is_shortest potentialD0 (by decide) (by decide) (by decide)
def dD1 : List Nat := [1820, 1822, 0, 18, 9243, 9239]
theorem potentialD1 : potentialValid edgesD dD1 = true := by decide
theorem shortestD10 : Walk edgesD 2 0 1820 ∧ ∀ l, Walk edgesD 2 0 l → 1820 ≤ l :=
  direct_is_shortest potentialD1 (by decide) (by decide) (by decide)
theorem shortestD12 : Walk edgesD 2 4 9243 ∧ ∀ l, Walk edgesD 2 4 l → 9243 ≤ l :=
  direct_is_shortest potentialD1 (by decide) (by decide) (by decide)
def dD2 : List Nat := [9247, 9249, 9243, 9231, 0, 16]
theorem potentialD2 : potentialValid edgesD dD2 = true := by decide
theorem shortestD20 : Walk edgesD 4 0 9247 ∧ ∀ l, Walk edgesD 4 0 l → 9247 ≤ l :=
  direct_is_shortest potentialD2 (by decide) (by decide) (by decide)
theorem shortestD21 : Walk edgesD 4 2 9243 ∧ ∀ l, Walk edgesD 4 2 l → 9243 ≤ l :=
  direct_is_shortest potentialD2 (by decide) (by decide) (by decide)

/-- Bottom group: physical port numbers [24, 27, 28, 31]; local indices 2i (normal), 2i+1 (reverse). -/
def edgesBottom : List Edge := [⟨0,1,16⟩, ⟨0,3,782⟩, ⟨0,6,784⟩, ⟨0,2,786⟩, ⟨0,7,786⟩, ⟨0,5,1564⟩, ⟨0,4,1576⟩, ⟨1,0,16⟩, ⟨1,3,780⟩, ⟨1,6,782⟩, ⟨1,2,784⟩, ⟨1,7,784⟩, ⟨1,5,1562⟩, ⟨1,4,1574⟩, ⟨2,7,8⟩, ⟨2,3,16⟩, ⟨2,6,18⟩, ⟨2,1,784⟩, ⟨2,0,786⟩, ⟨2,5,788⟩, ⟨2,4,800⟩, ⟨3,6,8⟩, ⟨3,2,16⟩, ⟨3,7,16⟩, ⟨3,1,780⟩, ⟨3,0,782⟩, ⟨3,5,790⟩, ⟨3,4,802⟩, ⟨4,5,18⟩, ⟨4,2,800⟩, ⟨4,7,800⟩, ⟨4,3,802⟩, ⟨4,6,804⟩, ⟨4,1,1574⟩, ⟨4,0,1576⟩, ⟨5,4,18⟩, ⟨5,2,788⟩, ⟨5,7,788⟩, ⟨5,3,790⟩, ⟨5,6,792⟩, ⟨5,1,1562⟩, ⟨5,0,1564⟩, ⟨6,3,8⟩, ⟨6,2,18⟩, ⟨6,7,18⟩, ⟨6,1,782⟩, ⟨6,0,784⟩, ⟨6,5,792⟩, ⟨6,4,804⟩, ⟨7,2,8⟩, ⟨7,3,16⟩, ⟨7,6,18⟩, ⟨7,1,784⟩, ⟨7,0,786⟩, ⟨7,5,788⟩, ⟨7,4,800⟩]
def dBottom0 : List Nat := [0, 16, 786, 782, 1576, 1564, 784, 786]
theorem potentialBottom0 : potentialValid edgesBottom dBottom0 = true := by decide
theorem shortestBottom01 : Walk edgesBottom 0 2 786 ∧ ∀ l, Walk edgesBottom 0 2 l → 786 ≤ l :=
  direct_is_shortest potentialBottom0 (by decide) (by decide) (by decide)
theorem shortestBottom02 : Walk edgesBottom 0 4 1576 ∧ ∀ l, Walk edgesBottom 0 4 l → 1576 ≤ l :=
  direct_is_shortest potentialBottom0 (by decide) (by decide) (by decide)
theorem shortestBottom03 : Walk edgesBottom 0 6 784 ∧ ∀ l, Walk edgesBottom 0 6 l → 784 ≤ l :=
  direct_is_shortest potentialBottom0 (by decide) (by decide) (by decide)
def dBottom1 : List Nat := [786, 784, 0, 16, 800, 788, 18, 8]
theorem potentialBottom1 : potentialValid edgesBottom dBottom1 = true := by decide
theorem shortestBottom10 : Walk edgesBottom 2 0 786 ∧ ∀ l, Walk edgesBottom 2 0 l → 786 ≤ l :=
  direct_is_shortest potentialBottom1 (by decide) (by decide) (by decide)
theorem shortestBottom12 : Walk edgesBottom 2 4 800 ∧ ∀ l, Walk edgesBottom 2 4 l → 800 ≤ l :=
  direct_is_shortest potentialBottom1 (by decide) (by decide) (by decide)
theorem shortestBottom13 : Walk edgesBottom 2 6 18 ∧ ∀ l, Walk edgesBottom 2 6 l → 18 ≤ l :=
  direct_is_shortest potentialBottom1 (by decide) (by decide) (by decide)
def dBottom2 : List Nat := [1576, 1574, 800, 802, 0, 18, 804, 800]
theorem potentialBottom2 : potentialValid edgesBottom dBottom2 = true := by decide
theorem shortestBottom20 : Walk edgesBottom 4 0 1576 ∧ ∀ l, Walk edgesBottom 4 0 l → 1576 ≤ l :=
  direct_is_shortest potentialBottom2 (by decide) (by decide) (by decide)
theorem shortestBottom21 : Walk edgesBottom 4 2 800 ∧ ∀ l, Walk edgesBottom 4 2 l → 800 ≤ l :=
  direct_is_shortest potentialBottom2 (by decide) (by decide) (by decide)
theorem shortestBottom23 : Walk edgesBottom 4 6 804 ∧ ∀ l, Walk edgesBottom 4 6 l → 804 ≤ l :=
  direct_is_shortest potentialBottom2 (by decide) (by decide) (by decide)
def dBottom3 : List Nat := [784, 782, 18, 8, 804, 792, 0, 18]
theorem potentialBottom3 : potentialValid edgesBottom dBottom3 = true := by decide
theorem shortestBottom30 : Walk edgesBottom 6 0 784 ∧ ∀ l, Walk edgesBottom 6 0 l → 784 ≤ l :=
  direct_is_shortest potentialBottom3 (by decide) (by decide) (by decide)
theorem shortestBottom31 : Walk edgesBottom 6 2 18 ∧ ∀ l, Walk edgesBottom 6 2 l → 18 ≤ l :=
  direct_is_shortest potentialBottom3 (by decide) (by decide) (by decide)
theorem shortestBottom32 : Walk edgesBottom 6 4 804 ∧ ∀ l, Walk edgesBottom 6 4 l → 804 ≤ l :=
  direct_is_shortest potentialBottom3 (by decide) (by decide) (by decide)

/-- The area count follows once the three slab types have been checked as
pairwise disjoint and the repeated slab is exactly translated. -/
def periodicCells (n : Nat) : Nat := 6152 + (n-2)*18171 + 18030

theorem periodicCells_closed {n : Nat} (hn : 3 ≤ n) : periodicCells n = 18171*n - 12160 := by
  unfold periodicCells
  omega

end HyperbolicBugma.Physical

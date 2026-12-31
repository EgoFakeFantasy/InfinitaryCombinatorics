import Formalizations.UniversalNull.AlignBoxes
import Formalizations.UniversalNull.RowTransport

/-! The side forced on a pinned box is determined by the labels of
its cells. Any tagged box below the same row must agree with it. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fam : Family_d pairs w P X F)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
variable {τ : M.Domain}
    (fe : fin E) (index : TapeIndex_d M w E J)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D V F G ψ)
    (hy : M.mem Y D) (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "lab" => Forest.Label_d M
variable {Q' ξ : M.Domain}
    (left : CellRow_d pairs w P E Q) (right : CellRow_d pairs w P E Q')
    (hN : M.mem N w)
    (src : TileRow_d pairs w P E Q N f) (dst : TileRow_d pairs w P E Q' N g)
    (move : ∀ c u v k n a l m b, ent c u f → ent c v g → Tile_d M u k n a →
        Tile_d M v l m b → Carries_d pairs w P h k n a l m b)
    (off : ∀ k x, M.mem k N → M.mem x P → (∀ c u, ent c u f → ¬ Covers_d M u k x) →
        ∃ j, M.mem j w ∧ ¬ M.mem j N ∧ Point_d M h k x j x)
    (fi : fn ξ E K) (cols : ColorRow pairs w P Q p ξ)
    (tags : TaggedRow pairs w P Q' L q ξ)

include hw py sys labels great hN src dst move off fi cols tags in
theoremₛ merge_rows (hp : M.mem p B) (hr : M.mem r B)
    (lp : Level_d M w P a p N) (lq : Level_d M w P a q N)
    (mv : Reindexed_d M w P h q r) :
    ∃ u, M.mem u B ∧ ent u p R ∧ ent u r R := by
  have fp := ((sys.2.1 p).mp hp).1
  have fr := ((sys.2.1 r).mp hr).1
  have comp k (hk : M.mem k w) x (hx : M.mem x P) i j (pi : lab p k x i) (rj : lab r k x j) :
      ent i j L ∨ ent j i L := by
    by_cases kn : M.mem k N
    · by_cases hit : ∃ c u, ent c u f ∧ Covers_d M u k x
      · obtain_dep ⟨c,u,cu,cov⟩ := hit
        obtain_dep ⟨d,e,pd,re,ed⟩ := match_colors Z hw py hN src dst move fi cols tags mv cu hx cov
        rw [Forest.unique Z fp pi pd,Forest.unique Z fr rj re]
        exact .inr ed
      obtain_dep ⟨l,hl,out,key⟩ := off k x kn hx (fun c u cu h => hit ⟨c,u,cu,h⟩)
      have ra := (mv k hk x hx l hl x hx key a).mpr (lq.1 l hl out x hx)
      rw [Forest.unique Z fr rj ra]
      exact .inl (great i (label_mem Z fp pi))
    rw [Forest.unique Z fp pi (lp.1 k hk kn x hx)]
    exact .inr (great j (label_mem Z fr rj))
  obtain_dep ⟨u,hu,up,ur,_⟩ := merge_forest Z hw sys labels hp hr comp
  exact ⟨u,hu,up,ur⟩

include enum onto hw py sys ord top names pool step reg fam labels great fe index single many group hy inv left right fi cols tags in
theoremₛ same_row (one : TrackBox_d M w P J Q I) (two : TrackBox_d M w P J Q' U)
    (hp : M.mem p B) (hq : M.mem q B)
    (yes : ForceSide_d M B R b w Y I p i) (no : ForceSide_d M B R b w Y U q j) :
    M.mem w i ↔ M.mem w j := by
  obtain_dep ⟨n,f,hn,sf⟩ := cell_tiles Z hw fe left
  obtain_dep ⟨m,g,hm,dg⟩ := cell_tiles Z hw fe right
  obtain_dep ⟨_,k,hk,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨_,l,hl,lq⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨x,hx,nx,mx⟩ := join_nat Z hw hn hm
  obtain_dep ⟨y,hy',ky,ly⟩ := join_nat Z hw hk hl
  obtain_dep ⟨N,hN,xn,yn⟩ := join_nat Z hw hx hy'
  have src := grow_row Z sf (fun i h => xn i (nx i h))
  have dst := grow_row Z dg (fun i h => xn i (mx i h))
  obtain_dep ⟨h,hh,move,off⟩ := row_transport Z hw py left right hN src dst sys.1 fam
  obtain_dep ⟨r,hr,mv,side⟩ := align_side Z enum onto hw py ord top names pool step reg fe index single
    many group hy inv left right hN src dst move one two hh hq no
  obtain_dep ⟨u,hu,up,ur⟩ := merge_rows Z hw py sys labels great hN src dst move off fi cols tags hp hr
    (level_mono lp (fun i h => yn i (ky i h))) (level_mono lq (fun i h => yn i (ly i h))) mv
  exact (yes u hu up).trans (side u hu ur).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

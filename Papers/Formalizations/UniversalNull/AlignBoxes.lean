import Formalizations.UniversalNull.BoxColors
import Formalizations.UniversalNull.CellTiles
import Formalizations.UniversalNull.BoxSide

/-! Transport a decision from one box to another by the row matching.
Only one of the two forests needs to be constant on its cells. -/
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

include enum onto hw py ord top names pool step reg fe index single many group hy inv left right hN src dst move in
theoremₛ align_side (one : TrackBox_d M w P J Q I) (two : TrackBox_d M w P J Q' U)
    (hh : M.mem h F) (hq : M.mem q B) (side : ForceSide_d M B R b w Y U q i) :
    ∃ r, M.mem r B ∧ Reindexed_d M w P h q r ∧ ForceSide_d M B R b w Y I r i := by
  obtain_dep ⟨_,_,ff⟩ := left.1
  obtain_dep ⟨_,_,gg⟩ := right.1
  obtain_dep ⟨_,sf⟩ := src.1
  obtain_dep ⟨_,dg⟩ := dst.1
  let Φ c A B := ent c A Q ∧ ent c B Q'
  refine box_side Z enum onto hw py ord top names pool step reg fe index single many group hy inv
    (Φ := Φ) ?_ ?_ ?_ ?_ hh (box_clopen Z hw py fe index right two) hq side
  · intro c hc
    obtain_dep ⟨A,_,ca⟩ := ff.2.2 c hc
    obtain_dep ⟨B,_,cb⟩ := gg.2.2 c hc
    exact ⟨A,B,ca,cb⟩
  · rintro c A B ⟨ca,cb⟩
    have hc := ff.input_mem_of_pairMember ca
    obtain_dep ⟨u,_,cu⟩ := sf.2.2 c hc
    obtain_dep ⟨v,_,cv⟩ := dg.2.2 c hc
    obtain_dep ⟨A',ca',k,hk,n,hn,a,_,tu,ta⟩ := src.2 c u cu
    obtain_dep ⟨B',cb',l,hl,m,hm,b,_,tv,tb⟩ := dst.2 c v cv
    obtain rfl := ff.1.2 _ _ _ ca' ca
    obtain rfl := gg.1.2 _ _ _ cb' cb
    have sub := (hw.isOrdinal kp).transitive N hN
    exact ⟨hc,k,sub _ hk,l,sub _ hl,n,sub _ hn,m,sub _ hm,a,b,ta,tb,move c u v k n a l m b cu cv tu tv⟩
  · intro u
    rw [one u]
    refine and_congr Iff.rfl ⟨fun H c A _ ok => H c A ok.1,?_⟩
    intro H c A ca
    obtain_dep ⟨B,_,cb⟩ := gg.2.2 c (ff.input_mem_of_pairMember ca)
    exact H c A B ⟨ca,cb⟩
  intro u
  rw [two u]
  refine and_congr Iff.rfl ⟨fun H c _ B ok => H c B ok.2,?_⟩
  intro H c B cb
  obtain_dep ⟨A,_,ca⟩ := ff.2.2 c (gg.input_mem_of_pairMember cb)
  exact H c A B ⟨ca,cb⟩

include hw py hN src dst move fi cols tags in
theoremₛ match_colors (mv : Reindexed_d M w P h q r)
    (cu : ent c u f) (hx : M.mem x P) (cover : Covers_d M u k x) :
    ∃ d e, lab p k x d ∧ lab r k x e ∧ ent e d L := by
  obtain_dep ⟨_,ff⟩ := src.1
  obtain_dep ⟨_,gg⟩ := dst.1
  have hc := ff.input_mem_of_pairMember cu
  obtain_dep ⟨d,_,cd⟩ := fi.2.2 c hc
  obtain_dep ⟨v,_,cv⟩ := gg.2.2 c hc
  obtain_dep ⟨A,ca,j,hj,n,hn,a,_,tu,ta⟩ := src.2 c u cu
  obtain_dep ⟨D,ce,l,hl,m,hm,b,_,tv,tb⟩ := dst.2 c v cv
  obtain ⟨rfl,ag⟩ := footprint tu cover
  have sub := (hw.isOrdinal kp).transitive N hN
  obtain_dep ⟨s,hs,sx⟩ := strip Z hw py ag
  obtain_dep ⟨y,hy',sy⟩ := attach Z hw py (sub _ hm) b s
  have xy := move c u v _ n a l m b cu cv tu tv x hx y hy' ⟨s,hs,sx,sy⟩
  obtain_dep ⟨z,hz,yz⟩ := unary_make Z hw py (sub _ hl) y
  obtain_dep ⟨i,hi,t',ht,it,e,qe,ed⟩ := tags c D d ce cd z
    ((tb z).mpr ⟨hz,y,hy',yz,sy.1⟩)
  obtain ⟨rfl,rfl⟩ := unary_decode Z hw py (sub _ hl) hi hy' ht yz it
  exact ⟨d,e,((color_iff Z hw py (sub _ hj) ta).mp (cols c A d ca cd)) x hx ag,
    (mv _ (sub _ hj) x hx _ (sub _ hl) _ hy' xy e).mpr qe,ed⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

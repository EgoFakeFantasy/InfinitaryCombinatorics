import Formalizations.UniversalNull.ContinuousPull
import Formalizations.UniversalNull.SqueezeNames

/-! Intersect the image with a fixed event. Disjoint sums survive even if this restriction loses all the mass. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open BooleanZF Compression Birth Samples RandomInput
variable (hw : M.IsOmega w) (alg : Cba_d pairs B S z)
local_alias "meetB" => Meet_d pairs B S
local_alias "negB" => fun x => Imp_d pairs B S x z
local_alias "supB" => Bsup_d pairs B S
open Forest Insertion
variable (ba : Cba_d pairs A E o) (hom : Bh_d pairs B S z A E o h) (ha : M.mem a A)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate BoxArrow_d / boxArrow_m (B A E h a j) in M using Λ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(j,B,A) ∧
    ∀ x v, entry_sat_l(x,v,j) ↔ ∃ y, entry_sat_l(x,y,h) ∧ BooleanZF.meet_sat_d(A,E,y,a,v)⟫

include ba hom ha in
theoremₛ box_arrow : ∃ j, BoxArrow_d pairs B A E h a j := by
  obtainₛ j,fj,read := ⟪x ∈ B ↦ v ∈ A | ∃ y, entry_sat_l(x,y,h) ∧ BooleanZF.meet_sat_d(A,E,y,a,v)⟫ using pairs
  case total =>
    intro x hx
    obtain_dep ⟨y,hy,xy⟩ := hom.function.2.2 _ hx
    obtain_dep ⟨v,m⟩ := ba.meet _ _ hy ha
    exact ⟨v,y,xy,m⟩
  case unique =>
    rintro x _ v t ⟨y,xy,m⟩ ⟨u,xu,n⟩
    obtain rfl := hom.function.1.2 _ _ _ xy xu
    exact m.unique_l pairs ba.order n
  case bound =>
    rintro x v _ ⟨_,_,m⟩
    exact m.1
  exact ⟨j,fj,fun _ _ => (read _ _).trans ⟨And.right,fun ⟨y,xy,m⟩ =>
    ⟨hom.function.input_mem_of_pairMember xy,y,xy,m⟩⟩⟩

include alg ba hom ha in
theoremₛ box_split (box : BoxArrow_d pairs B A E h a j)
    (xu : ent x u j) (yv : ent y v j) (dr : ent d r j)
    (dis : meetB x y z) (join : Join_d pairs B S x y d) :
    Meet_d pairs A E u v o ∧ Join_d pairs A E u v r := by
  obtain_dep ⟨X,xx,mx⟩ := (box.2 _ _).mp xu
  obtain_dep ⟨Y,yy,my⟩ := (box.2 _ _).mp yv
  obtain_dep ⟨T,dt,mt⟩ := (box.2 _ _).mp dr
  have sep := hom.meet _ _ _ _ _ _ xx yy hom.zero dis
  have un := bh_join Z alg.toBoolean_d ba.toBoolean_d hom xx yy dt join
  have hx := hom.function.output_mem_of_pairMember xx
  have hy := hom.function.output_mem_of_pairMember yy
  refine ⟨⟨ba.bot_mem,?_⟩,mt.1,?_⟩
  · intro c hc
    constructor
    · intro co
      exact ⟨ba.order.trans _ _ _ hc ba.bot_mem mx.1 co (ba.bot_le _ mx.1),
        ba.order.trans _ _ _ hc ba.bot_mem my.1 co (ba.bot_le _ my.1)⟩
    rintro ⟨cu,cv⟩
    exact (sep.2 _ hc).mpr ⟨((mx.2 _ hc).mp cu).1,((my.2 _ hc).mp cv).1⟩
  intro c hc
  obtain_dep ⟨s,imp⟩ := ba.imp _ _ ha hc
  exact (imp.adjoint_l pairs ba.order un.1 mt).symm.trans ((un.2 _ imp.1).trans
    (and_congr (imp.adjoint_l pairs ba.order hx mx) (imp.adjoint_l pairs ba.order hy my)))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

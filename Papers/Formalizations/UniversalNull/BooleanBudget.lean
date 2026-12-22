import Formalizations.UniversalNull.SmallCompletion
import Formalizations.UniversalNull.ClosedAlgebra

/-! In one step close a small family under all its countable suprema, binary meets and complements. CH is needed for the first bound. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput
variable (alg : Cba_d pairs B S z) (cc : Ccc_d M pairs w B S z)
    (ia : M.IsInfiniteCardinal pairs w a) (sa : Ground.Level_d pairs w a)
    (reg : M.IsRegularCardinal pairs a)

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate HullStep_d / hullStep_m (w B S z E Y) in M using I₀ :=
  ⟪E ⊆ Y ∧
    (∀ D, D ⊆ E → Formula.satisfies_cardinalLessOrEqual_iff(D,w) →
      ∀ s, BooleanZF.bsup_sat_l(B,S,D,s) → s ∈ Y) ∧
    (∀ x ∈ E, ∀ y ∈ E, ∀ d, BooleanZF.meet_sat_d(B,S,x,y,d) → d ∈ Y) ∧
    ∀ x ∈ E, ∀ n, BooleanZF.imp_sat_l(B,S,x,z,n) → n ∈ Y⟫

include hw alg ia sa in
theoremₛ boolean_budget (eb : M.MemberSubset E B) (size : card E a) :
    ∃ Y, M.MemberSubset Y B ∧ card Y a ∧ HullStep_d pairs w B S z E Y := by
  obtainₛ A,cut := ⟪I ∈ 𝒫(E) | Formula.satisfies_cardinalLessOrEqual_iff(I,w)⟫ using pairs
  have sa' := small_subsets Z hw ia sa (CantorMass.refl Z w) size (fun I h => (cut I).mp h)
  obtainₛ f,ff,sup := ⟪I ∈ A ↦ x ∈ B | BooleanZF.bsup_sat_l(B,S,I,x)⟫ using pairs
  case total => exact fun _ hi => alg.sup _ (fun _ h => eb _ (((cut _).mp hi).1 _ h))
  case unique =>
    exact fun _ _ _ _ p q => alg.order.antisymm _ _ p.1 q.1 (p.2.2 _ q.1 q.2.1) (q.2.2 _ p.1 p.2.1)
  case bound => exact fun _ _ _ h => h.1
  obtainₛ D,pr := ⟪E × E⟫ using pairs
  obtainₛ g,fg,meet := ⟪p ∈ D ↦ d ∈ B | ∃ x y, kpair_sat_l(p,x,y) ∧
    BooleanZF.meet_sat_d(B,S,x,y,d)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨x,hx,y,hy,xy⟩ := (pr _).mp hp
    obtain ⟨d,m⟩ := alg.meet _ _ (eb _ hx) (eb _ hy)
    exact ⟨d,x,y,xy,m⟩
  case unique =>
    rintro p _ d e ⟨x,y,px,m⟩ ⟨u,v,pu,n⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M px pu
    exact m.unique_l pairs alg.order n
  case bound => exact fun _ _ _ ⟨_,_,_,m⟩ => m.1
  obtainₛ h,fh,neg := ⟪x ∈ E ↦ y ∈ B | BooleanZF.imp_sat_l(B,S,x,z,y)⟫ using pairs
  case total => exact fun _ hx => alg.imp _ _ (eb _ hx) alg.bot_mem
  case unique => exact fun _ _ _ _ p q => p.unique_l pairs alg.order q
  case bound => exact fun _ _ _ n => n.1
  obtainₛ F,rf := ⟪ranₛ(f)⟫
  obtainₛ G,rg := ⟪ranₛ(g)⟫
  obtainₛ H,rh := ⟪ranₛ(h)⟫
  obtainₛ U,un := ⟪E ∪ F⟫
  obtainₛ V,vn := ⟪G ∪ H⟫
  obtainₛ Y,yn := ⟪U ∪ V⟫
  have su := ZF.infinite_union_two_l pairs zf hw ia size
    (CantorMass.trans Z (family_size Z ff rf) sa') un
  have sv := ZF.infinite_union_two_l pairs zf hw ia
    (CantorMass.trans Z (family_size Z fg rg) (ZF.infinite_product_l pairs zf hw ia size size pr))
    (CantorMass.trans Z (family_size Z fh rh) size) vn
  refine ⟨Y,?_,ZF.infinite_union_two_l pairs zf hw ia su sv yn,
    fun _ x => (yn _).mpr (.inl ((un _).mpr (.inl x))),?_,?_,?_⟩
  · intro x hx
    rcases (yn _).mp hx with hu | hv
    · rcases (un _).mp hu with he | hf
      · exact eb _ he
      exact ((rf _).mp hf).elim fun _ p => ff.output_mem_of_pairMember p
    rcases (vn _).mp hv with hg | hh
    · exact ((rg _).mp hg).elim fun _ p => fg.output_mem_of_pairMember p
    exact ((rh _).mp hh).elim fun _ p => fh.output_mem_of_pairMember p
  · intro I ie cnt x ix
    exact (yn _).mpr (.inl ((un _).mpr (.inr ((rf _).mpr
      ⟨I,(sup _ _).mpr ⟨(cut _).mpr ⟨ie,cnt⟩,ix⟩⟩))))
  · intro x hx y hy d m
    obtain_dep ⟨p,xy⟩ := (pairs).total x y
    exact (yn _).mpr (.inr ((vn _).mpr (.inl ((rg _).mpr
      ⟨p,(meet _ _).mpr ⟨(pr _).mpr ⟨x,hx,y,hy,xy⟩,x,y,xy,m⟩⟩))))
  intro x hx y n
  exact (yn _).mpr (.inr ((vn _).mpr (.inr ((rh _).mpr ⟨x,(neg _ _).mpr ⟨hx,n⟩⟩))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.LayoutBook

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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

variable (M : Structure.{u}) in
set_predicate TagValue_d / tagValue_m (r h f α x) in M :=
  ⟪∃ p n, entry_sat_l(p,x,f) ∧ entry_sat_l(p,n,h) ∧ entry_sat_l(α,n,r)⟫

variable (M : Structure.{u}) in
set_predicate KeepsTags_d / keepsTags_m (r h f s l g Φ) in M :=
  ⟪∀ α x y, tagValue_sat_l(r,h,f,α,x) → entry_sat_l(x,y,Φ) → tagValue_sat_l(s,l,g,α,y)⟫

variable (bk : LayoutBook_d pairs a c u Λ I J O H)
    (atI : Placed_d pairs c u Λ i d X θ r E v h W)
    (atJ : Placed_d pairs c u Λ j e Y η s F t l U)
    (ok : Printable_d pairs w a k θ E v h)
variable (alg : BooleanZF.Cba_d pairs A T z) (num : TaggedTop_d pairs E v A T z f)
    (other : BooleanZF.Cba_d pairs B S o) (nums : TaggedTop_d pairs F t B S o g)

include bk atI atJ alg num other nums in
theoremₛ placed_arrow (sub : M.MemberSubset E a) (sub' : M.MemberSubset F a)
    (hom : BooleanZF.Cbh_d pairs A T z B S o Φ)
    (inj : ∀ x y p, ent x p Φ → ent y p Φ → x = y) (keep : KeepsTags_d M r h f s l g Φ) :
    StageArrow_d pairs a J O H i j := by
  obtain_dep ⟨H₀,left,src⟩ := placed_top Z bk atI sub alg num
  obtain_dep ⟨H₁,right,dst⟩ := placed_top Z bk atJ sub' other nums
  refine ⟨A,T,z,f,H₀,B,S,o,g,H₁,Φ,left,right,hom,inj,?_⟩
  intro p x y q px xy qy α pa
  obtain_dep ⟨_,n,pn,an⟩ := (src.2 _ _).mp pa
  obtain_dep ⟨b,m,by',bm,am⟩ := keep α x y ⟨p,n,px,pn,an⟩ xy
  obtain rfl := nums.1.2 _ _ _ by' qy
  exact (dst.2 _ _).mpr ⟨sub' _ (nums.1.1.input_mem_of_pairMember qy),m,bm,am⟩

include atI num ok in
theoremₛ tag_value_unique (one : TagValue_d M r h f α x) (two : TagValue_d M r h f α y) :
    x = y := by
  obtain_dep ⟨p,n,px,pn,an⟩ := one
  obtain_dep ⟨q,m,qy,qm,am⟩ := two
  have rk := atI.2.2.2.2.2.1.1.1
  obtain rfl := rk.1.2 _ _ _ an am
  obtain rfl := ok.2.2.2.2.1 _ (num.1.1.input_mem_of_pairMember px)
    _ (num.1.1.input_mem_of_pairMember qy) _ (rk.output_mem_of_pairMember an) pn qm
  exact num.1.1.1.2 _ _ _ px qy

include atI num ok in
theoremₛ has_tag_value (xa : M.mem x A) (nz : x ≠ z) :
    ∃ α, M.mem α X ∧ TagValue_d M r h f α x := by
  obtain_dep ⟨p,px⟩ := num.2.2.1 _ xa nz
  obtain_dep ⟨n,nθ,pn⟩ := ok.2.2.2.1 _ (num.1.1.input_mem_of_pairMember px)
  obtain_dep ⟨α,hα,an⟩ := atI.2.2.2.2.2.1.2 _ nθ
  exact ⟨α,hα,p,n,px,pn,an⟩

theoremₛ keeps_tags_compose (one : KeepsTags_d M r h f s l g Φ)
    (two : KeepsTags_d M s l g u v b Ψ) (comp : Composite_d M Φ Ψ Θ) :
    KeepsTags_d M r h f u v b Θ := by
  intro α x z ax xz
  obtain_dep ⟨y,xy,yz⟩ := (comp _ _).mp xz
  exact two _ _ _ (one _ _ _ ax xy) yz

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

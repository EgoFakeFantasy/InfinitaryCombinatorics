import Formalizations.UniversalNull.PlacedTemplate
import Formalizations.UniversalNull.TaggedTop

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
open Forest Insertion Samples

variable (M : Structure.{u}) in
set_predicate NamesTop_d / namesTop_m (X A z N) in M :=
  ⟪(∀ α x, entry_sat_l(α,x,N) → α ∈ X ∧ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
    (∀ α x y, entry_sat_l(α,x,N) → entry_sat_l(α,y,N) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ α, entry_sat_l(α,x,N)⟫

theoremₛ number_top (small : card A a) (T z : M.Domain) :
    ∃ E v f, M.MemberSubset E a ∧ M.IsSetRelationOn pairs v E ∧ TaggedTop_d pairs E v A T z f := by
  obtain_dep ⟨j,fnj,inj⟩ := small
  obtainₛ E,points := ⟪p ∈ a | ∃ x, entry_sat_l(x,p,j) ∧ ¬ x = z⟫
  obtainₛ f,ff,read := ⟪p ∈ E ↦ x ∈ A | entry_sat_l(x,p,j) ∧ ¬ x = z⟫ using pairs
  case unique => exact fun p _ x y h g => inj _ _ _ h.1 g.1
  case bound => exact fun p x _ h => fnj.input_mem_of_pairMember h.1
  obtainₛ v,gr,ord := ⟪p,q ∈ E | ∃ x y, entry_sat_l(p,x,f) ∧ entry_sat_l(q,y,f) ∧
    entry_sat_l(x,y,T)⟫ using pairs
  refine ⟨E,v,f,fun p hp => ((points _).mp hp).1,gr,⟨ff,?_⟩,
    fun p x px => ((read p x).mp px).2.2,?_,?_⟩
  · intro p q x px qx
    exact fnj.1.2 _ _ _ ((read _ _).mp px).2.1 ((read _ _).mp qx).2.1
  · intro x hx nz
    obtain_dep ⟨p,pa,xp⟩ := fnj.2.2 _ hx
    exact ⟨p,(read _ _).mpr ⟨(points _).mpr ⟨pa,x,xp,nz⟩,xp,nz⟩⟩
  intro p q x y px qy
  refine (ord p q).trans ⟨?_,fun xy => ⟨ff.input_mem_of_pairMember px,
    ff.input_mem_of_pairMember qy,x,y,px,qy,xy⟩⟩
  rintro ⟨_,_,l,m,pl,qm,lm⟩
  obtain rfl := ff.1.2 _ _ _ px pl
  obtain rfl := ff.1.2 _ _ _ qy qm
  exact lm

theoremₛ number_tags (rk : Or_subset_rank_d pairs X θ r)
    (num : TaggedTop_d pairs E v A T z f) (N : M.Domain) :
    ∃ h, (∀ p, M.mem p h → ∃ x, M.mem x E ∧ ∃ j, M.mem j θ ∧ KPair_d M p x j) ∧
      ∀ x j, ent x j h ↔ ∃ α b, ent α j r ∧ ent x b f ∧ ent α b N := by
  obtainₛ S,sum := ⟪E ∪ θ⟫
  obtainₛ h,gr,read := ⟪x,j ∈ S | ∃ α b, entry_sat_l(α,j,r) ∧ entry_sat_l(x,b,f) ∧
    entry_sat_l(α,b,N)⟫ using pairs
  have law x j : ent x j h ↔ ∃ α b, ent α j r ∧ ent x b f ∧ ent α b N := by
    refine (read x j).trans ⟨fun p => p.2.2,?_⟩
    rintro ⟨α,b,aj,xb,ab⟩
    exact ⟨(sum _).mpr (.inl (num.1.1.input_mem_of_pairMember xb)),
      (sum _).mpr (.inr (rk.2.1.1.1.output_mem_of_pairMember aj)),α,b,aj,xb,ab⟩
  refine ⟨h,?_,law⟩
  intro p hp
  obtain_dep ⟨x,j,xj⟩ := gr.1 _ hp
  obtain_dep ⟨α,b,aj,xb,_⟩ := (law _ _).mp ⟨p,xj,hp⟩
  exact ⟨x,num.1.1.input_mem_of_pairMember xb,j,rk.2.1.1.1.output_mem_of_pairMember aj,xj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

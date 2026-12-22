import Formalizations.UniversalNull.TagLift
import Formalizations.UniversalNull.ImageSpeed
import Formalizations.UniversalNull.PriceRestriction

/-! Keep the serial of every positive value in the image of a complete subalgebra. -/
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
variable (base : BooleanZF.Cba_d pairs B S o) (alg : BooleanZF.Cba_d pairs A T z)
    (hom : BooleanZF.Cbh_d pairs B S o A T z Φ)
    (inj : ∀ x y t, ent x t Φ → ent y t Φ → x = y)
    (num : TaggedTop_d pairs E v A T z f)
    (thin : ∀ p, M.mem p F ↔ M.mem p E ∧ ent m p L)
    (image : ∀ p x, ent p x f → (ent m p L ↔ ∃ y, ent y x Φ))

include base alg hom in
theoremₛ top_in_range (hx : M.mem x A) (top : ∀ y, M.mem y A → ent y x T) :
    ∃ y, ent y x Φ := by
  obtain_dep ⟨y,adj⟩ := BooleanZF.Cbh_d.adjoint_value_l pairs zf hom base alg.toBoolean_d hx
  obtain_dep ⟨t,ht,yt⟩ := hom.function.2.2 _ adj.2.1
  have xt := (adj.2.2 _ _ yt).mpr (base.order.refl _ adj.2.1)
  exact ⟨y,(alg.order.antisymm _ _ ht hx (top _ ht) xt) ▸ yt⟩

include base alg hom num thin image in
theoremₛ top_at_cut (hp : M.mem p E) (top : ∀ q, M.mem q E → ent q p v) : M.mem p F := by
  obtain_dep ⟨x,hx,px⟩ := num.1.1.2.2 _ hp
  refine (thin _).mpr ⟨hp,(image _ _ px).mpr (top_in_range Z base alg hom hx ?_)⟩
  intro y hy
  by_cases eq : y = z
  · exact eq.symm ▸ alg.bot_le x hx
  obtain_dep ⟨q,qy⟩ := num.2.2.1 y hy eq
  exact (num.2.2.2 _ _ _ _ qy px).mp (top _ (num.1.1.input_mem_of_pairMember qy))

include base alg hom inj num thin image in
theoremₛ cut_serial :
    ∃ g, TaggedTop_d pairs F v B S o g ∧
      ∀ p y, ent p y g ↔ ∃ x, ent p x f ∧ ent y x Φ := by
  obtainₛ g,fg,rule := ⟪p ∈ F ↦ y ∈ B | ∃ x, entry_sat_l(p,x,f) ∧ entry_sat_l(y,x,Φ)⟫ using pairs
  case total =>
    intro p hp
    obtain ⟨he,mp⟩ := (thin _).mp hp
    obtain_dep ⟨x,_,px⟩ := num.1.1.2.2 _ he
    obtain_dep ⟨y,yx⟩ := (image _ _ px).mp mp
    exact ⟨y,x,px,yx⟩
  case unique =>
    rintro p _ a b ⟨x,px,ax⟩ ⟨t,pt,bt⟩
    obtain rfl := num.1.1.1.2 _ _ _ px pt
    exact inj _ _ _ ax bt
  case bound =>
    rintro p y _ ⟨_,_,yx⟩
    exact hom.function.input_mem_of_pairMember yx
  have law p y : ent p y g ↔ ∃ x, ent p x f ∧ ent y x Φ :=
    (rule _ _).trans ⟨And.right,fun h => by
      obtain ⟨x,px,yx⟩ := h
      exact ⟨(thin _).mpr ⟨num.1.1.input_mem_of_pairMember px,(image _ _ px).mpr ⟨y,yx⟩⟩,x,px,yx⟩⟩
  refine ⟨g,⟨⟨fg,?_⟩,?_,?_,?_⟩,law⟩
  · intro p q y py qy
    obtain_dep ⟨x,px,yx⟩ := (law _ _).mp py
    obtain_dep ⟨t,qt,yt⟩ := (law _ _).mp qy
    obtain rfl := hom.function.1.2 _ _ _ yx yt
    exact num.1.2 _ _ _ px qt
  · rintro p y py rfl
    obtain_dep ⟨x,px,ox⟩ := (law _ _).mp py
    exact num.2.1 _ _ px (hom.function.1.2 _ _ _ ox hom.zero)
  · intro y hy nz
    obtain_dep ⟨x,hx,yx⟩ := hom.function.2.2 _ hy
    obtain_dep ⟨p,px⟩ := num.2.2.1 _ hx (fun eq => nz (inj _ _ _ (eq ▸ yx) hom.zero))
    exact ⟨p,(law _ _).mpr ⟨x,px,yx⟩⟩
  intro p q a b pa qb
  obtain_dep ⟨x,px,ax⟩ := (law _ _).mp pa
  obtain_dep ⟨y,qy,by'⟩ := (law _ _).mp qb
  exact (num.2.2.2 _ _ _ _ px qy).trans (embedding_le Z base alg hom inj ax by').symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

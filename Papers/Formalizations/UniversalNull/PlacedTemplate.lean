import Formalizations.UniversalNull.PetalRanks

/-! An ordinal colour records the full abstract diagram W and its local numbering. The support X places its positions in c. The distinguished position u is reserved for the top of the weakest stage. -/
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

variable (M : Structure.{u}) in
set_predicate Template_d / template_m (d θ E v h W) in M :=
  ⟪∃ p q t, kpair_sat_l(d,θ,p) ∧ kpair_sat_l(p,E,q) ∧ kpair_sat_l(q,v,t) ∧ kpair_sat_l(t,h,W)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Placed_d / placed_m (c u Λ i d X θ r E v h W) in M using I₀ :=
  ⟪(∃ b, kpair_sat_l(i,b,X) ∧ entry_sat_l(d,b,Λ)) ∧ X ⊆ c ∧ u ∈ X ∧
    template_sat_l(d,θ,E,v,h,W) ∧ or_subset_rank_sat_l(X,θ,r)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Layout_d / layout_m (c u Λ i) in M using I₀ :=
  ⟪∃ d X θ r E v h W, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W)⟫

include Z in
theoremₛ template_exists (θ E v h W : M.Domain) : ∃ d, Template_d M d θ E v h W := by
  obtain_dep ⟨t,ht⟩ := (pairs).total h W
  obtain_dep ⟨q,hq⟩ := (pairs).total v t
  obtain_dep ⟨p,hp⟩ := (pairs).total E q
  obtain_dep ⟨d,hd⟩ := (pairs).total θ p
  exact ⟨d,p,q,t,hd,hp,hq,ht⟩

theoremₛ template_unique (one : Template_d M d θ E v h W) (two : Template_d M d η F y g U) :
    θ = η ∧ E = F ∧ v = y ∧ h = g ∧ W = U := by
  obtain_dep ⟨p,q,t,dp,pq,qt,th⟩ := one
  obtain_dep ⟨p',q',t',dp',pq',qt',th'⟩ := two
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M dp dp'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pq pq'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qt qt'
  exact ⟨rfl,rfl,rfl,kpair_injective_l M th th'⟩

include col oc in
theoremₛ placed_unique (one : Placed_d pairs c u Λ i d X θ r E v h W)
    (two : Placed_d pairs c u Λ i e Y η s F y g U) :
    d = e ∧ X = Y ∧ θ = η ∧ r = s ∧ E = F ∧ v = y ∧ h = g ∧ W = U := by
  obtain_dep ⟨⟨b,bx,db⟩,sub,_,tp,rk⟩ := one
  obtain_dep ⟨⟨b',by',eb⟩,_,_,tp',rk'⟩ := two
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M bx by'
  obtain rfl := col.2 _ _ _ db eb
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := template_unique tp tp'
  exact ⟨rfl,rfl,rfl,(unique_rank Z oc sub rk rk').1,rfl,rfl,rfl,rfl⟩

include col in
theoremₛ layouts (c u : M.Domain) : ∃ I, ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i := by
  obtainₛ T,pt := ⟪𝒫(c)⟫
  obtainₛ A,pr := ⟪k × T⟫ using pairs
  obtainₛ I,read := ⟪i ∈ A | layout_sat_l(c,u,Λ,i)⟫ using pairs
  refine ⟨I,fun i => (read i).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain_dep ⟨d,X,θ,r,E,v,h,W,⟨b,bx,db⟩,sub,_⟩ := h
  exact (pr _).mpr ⟨b,col.1.output_mem_of_pairMember db,X,(pt _).mpr sub,bx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

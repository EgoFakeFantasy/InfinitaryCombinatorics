import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.StateLevels

/-! Each strict bond records its retraction followed by its section. Conditions of the direct limit will be the threads generated at one stage. -/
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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}

section
variable (M : Structure.{u})
set_predicate OrderAt_d / orderAt_m (E i D V) in M :=
  ⟪∃ v, entry_sat_l(i,v,E) ∧ kpair_sat_l(v,D,V)⟫

set_predicate PointAt_d / pointAt_m (E i p) in M :=
  ⟪∃ D V, OrderAt_d(E,i,D,V) ∧ p ∈ D⟫

set_predicate Passage_d / passage_m (A i j p q) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,j) ∧ Formula.satisfies_extensionalEq_iff_eq(p,q)) ∨
    (i ∈ j ∧ ∃ f L, priceLink_sat_l(A,i,j,f,L) ∧ entry_sat_l(p,q,L)) ∨
    (j ∈ i ∧ ∃ f L, priceLink_sat_l(A,j,i,f,L) ∧ entry_sat_l(p,q,f))⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OrderChain_d / orderChain_m (θ E A) in M using I₀ :=
  ⟪Formula.satisfies_isOrdinal_iff(θ) ∧ singleRow_sat_l(E) ∧ singleRow_sat_l(A) ∧
    (∀ i ∈ θ, ∃ D V, orderAt_sat_l(E,i,D,V) ∧ cond_order_sat_l(D,V,D)) ∧
    (∀ j ∈ θ, ∀ i ∈ j, ∃ f L, priceLink_sat_l(A,i,j,f,L)) ∧
    (∀ j ∈ θ, ∀ i ∈ j, ∀ D V C S f L, orderAt_sat_l(E,i,D,V) → orderAt_sat_l(E,j,C,S) →
      priceLink_sat_l(A,i,j,f,L) → Insertion.projection_sat_l(C,S,D,V,f) ∧ section_sat_l(C,S,D,V,f,L)) ∧
    ∀ k ∈ θ, ∀ j ∈ k, ∀ i ∈ j, ∀ f L g I h J, priceLink_sat_l(A,i,j,f,L) →
      priceLink_sat_l(A,j,k,g,I) → priceLink_sat_l(A,i,k,h,J) →
      composite_sat_l(g,f,h) ∧ composite_sat_l(L,I,J)⟫

variable (line : OrderChain_d pairs θ E A)
local_alias "endpoints" => line.2.2.2.1
local_alias "bond" => line.2.2.2.2.1
local_alias "joins" => line.2.2.2.2.2.1
local_alias "triples" => line.2.2.2.2.2.2
include line

theoremₛ same_order_at (e : OrderAt_d M E i D V) (u : OrderAt_d M E i U T) :
    D = U ∧ V = T := by
  obtain_dep ⟨_,iv,dv⟩ := e
  obtain_dep ⟨_,iw,ut⟩ := u
  obtain rfl := line.2.1 _ _ _ iv iw
  exact kpair_injective_l M dv ut

theoremₛ point_at (e : OrderAt_d M E i D V) (p : M.Domain) :
    PointAt_d M E i p ↔ M.mem p D := by
  refine ⟨?_,fun hp => ⟨D,V,e,hp⟩⟩
  rintro ⟨_,_,u,hp⟩
  obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
  exact hp

theoremₛ chain_order (hi : M.mem i θ) (e : OrderAt_d M E i D V) : Cond_order_d M D V D := by
  obtain_dep ⟨_,_,u,ord⟩ := endpoints _ hi
  obtain ⟨rfl,rfl⟩ := same_order_at Z line e u
  exact ord

theoremₛ chain_link (hj : M.mem j θ) (ij : M.mem i j)
    (e : OrderAt_d M E i D V) (u : OrderAt_d M E j U T)
    (a : PriceLink_d M A i j f L) : Projection_d pairs U T D V f ∧ Section_d pairs U T D V f L :=
  joins _ hj _ ij _ _ _ _ _ _ e u a

theoremₛ chain_pass (hi : M.mem i θ) (hj : M.mem j θ) (hp : PointAt_d M E i p) :
    ∃ q, PointAt_d M E j q ∧ Passage_d M A i j p q := by
  obtain_dep ⟨D,V,e,hp⟩ := hp
  obtain_dep ⟨U,T,u,_⟩ := endpoints _ hj
  rcases line.1.compare_eq_l Z.1 hi hj with rfl | ij | ji
  · exact ⟨p,⟨D,V,e,hp⟩,.inl ⟨rfl,rfl⟩⟩
  · obtain_dep ⟨f,L,a⟩ := bond _ hj _ ij
    obtain_dep ⟨q,hq,pq⟩ := (chain_link Z line hj ij e u a).2.1.2.2 _ hp
    exact ⟨q,⟨U,T,u,hq⟩,.inr (.inl ⟨ij,f,L,a,pq⟩)⟩
  obtain_dep ⟨f,L,a⟩ := bond _ hi _ ji
  obtain_dep ⟨q,hq,pq⟩ := (chain_link Z line hi ji u e a).1.1.2.2 _ hp
  exact ⟨q,⟨U,T,u,hq⟩,.inr (.inr ⟨ji,f,L,a,pq⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

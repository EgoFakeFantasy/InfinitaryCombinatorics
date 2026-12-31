import Formalizations.UniversalNull.QuotientRatings

/-! An internal chain uses one table for the vertical projections and one for pairs of horizontal sections. The names are chosen later. -/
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
set_predicate SingleRow_d / singleRow_m (E) in M :=
  ⟪∀ i x y, entry_sat_l(i,x,E) → entry_sat_l(i,y,E) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate PriceLevel_d / priceLevel_m (E i D V b C S f) in M :=
  ⟪∃ u x y p q, entry_sat_l(i,u,E) ∧ kpair_sat_l(u,x,y) ∧ kpair_sat_l(x,p,b) ∧
    kpair_sat_l(p,D,V) ∧ kpair_sat_l(y,q,f) ∧ kpair_sat_l(q,C,S)⟫

set_predicate PriceLink_d / priceLink_m (A i j L I) in M :=
  ⟪∃ x y, kpair_sat_l(x,i,j) ∧ entry_sat_l(x,y,A) ∧ kpair_sat_l(y,L,I)⟫

set_predicate LevelRate_d / levelRate_m (w E i t) in M :=
  ⟪∃ D V b C S f, PriceLevel_d(E,i,D,V,b,C,S,f) ∧ namedRate_sat_l(w,D,V,b,C,S,f,t)⟫

set_predicate RatePass_d / ratePass_m (E A i j t u) in M :=
  ⟪∃ D V b C S f L I v, PriceLevel_d(E,j,D,V,b,C,S,f) ∧ PriceLink_d(A,i,j,L,I) ∧
    nmap_sat_l(L,t,v) ∧ namedAgreement_sat_l(D,V,b,v,I,u)⟫
end

theoremₛ same_level (one : SingleRow_d M E)
    (p : PriceLevel_d M E i D V b C S f) (q : PriceLevel_d M E i U T c X R h) :
    D = U ∧ V = T ∧ b = c ∧ C = X ∧ S = R ∧ f = h := by
  obtain_dep ⟨_,_,_,_,_,ea,xy,pb,dv,qf,cs⟩ := p
  obtain_dep ⟨_,_,_,_,_,eb,wz,mc,ut,nh,xr⟩ := q
  obtain rfl := one _ _ _ ea eb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xy wz
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pb mc
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M qf nh
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M dv ut
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M cs xr
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

include Z in
theoremₛ same_link (one : SingleRow_d M A)
    (p : PriceLink_d M A i j L I) (q : PriceLink_d M A i j F G) : L = F ∧ I = G := by
  obtain_dep ⟨_,_,xy,xp,li⟩ := p
  obtain_dep ⟨_,_,wz,wq,fg⟩ := q
  obtain rfl := kpair_unique_l M Z.1 xy wz
  obtain rfl := one _ _ _ xp wq
  exact kpair_injective_l M li fg

theoremₛ read_level (one : SingleRow_d M E)
    (p : PriceLevel_d M E i D V b C S f) (rate : LevelRate_d M w E i t) :
    NamedRate_d M w D V b C S f t := by
  obtain_dep ⟨_,_,_,_,_,_,q,nt⟩ := rate
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level one p q
  exact nt

include Z in
theoremₛ read_pass (one : SingleRow_d M E) (two : SingleRow_d M A)
    (p : PriceLevel_d M E j D V b C S f) (a : PriceLink_d M A i j L I)
    (pass : RatePass_d M E A i j t u) :
    ∃ v, Nmap_d M L t v ∧ NamedAgreement_d M D V b v I u := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,v,q,b,tv,ok⟩ := pass
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := same_level one p q
  obtain ⟨rfl,rfl⟩ := same_link Z two a b
  exact ⟨v,tv,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

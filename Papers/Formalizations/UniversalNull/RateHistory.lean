import Formalizations.UniversalNull.PassChain

/-! At an internal limit collect exactly the mapped names from the active tail of the history by replacement. -/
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
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (chain : StateChain_d pairs w θ E A)
local_alias "vertex" => chain.2.2.2.1
local_alias "links" => chain.2.2.2.2.1
local_alias "rows" => chain.2.1
local_alias "edges" => chain.2.2.1
variable (hk : M.mem k θ) (rk : M.mem r k)
    (lim : ∀ j, M.mem j k → ∃ i, M.mem i k ∧ M.mem j i)
    (seq : M.IsSequenceOfLength pairs s k)

section
variable (M : Structure.{u})
set_predicate Active_d / active_m (r i) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(r,i) ∨ r ∈ i⟫

set_predicate ExtendsRates_d / extendsRates_m (E A r s k v) in M :=
  ⟪∀ j ∈ k, Active_d(r,j) → ∀ t, entry_sat_l(j,t,s) → ratePass_sat_l(E,A,j,k,t,v)⟫

set_predicate RateChoice_d / rateChoice_m (w E A r u s k v) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(r,k) → Formula.satisfies_extensionalEq_iff_eq(v,u)) ∧
    (Active_d(r,k) → levelRate_sat_l(w,E,k,v) ∧ ExtendsRates_d(E,A,r,s,k,v))⟫

set_predicate RateHistory_d / rateHistory_m (w E A r u s k) in M :=
  ⟪∀ i ∈ k, ∀ t, entry_sat_l(i,t,s) → RateChoice_d(w,E,A,r,u,s,i,t)⟫

set_predicate RateRow_d / rateRow_m (A s k i p) in M :=
  ⟪∃ L I t v, priceLink_sat_l(A,i,k,L,I) ∧ entry_sat_l(i,t,s) ∧ nmap_sat_l(L,t,v) ∧ kpair_sat_l(p,I,v)⟫

set_predicate HistoryImage_d / historyImage_m (A r s k F) in M :=
  ⟪∀ I v, entry_sat_l(I,v,F) ↔ ∃ i ∈ k, Active_d(r,i) ∧
    ∃ L t, priceLink_sat_l(A,i,k,L,I) ∧ entry_sat_l(i,t,s) ∧ nmap_sat_l(L,t,v)⟫
end

include chain hk seq in
theoremₛ history_image (r : M.Domain) : ∃ F, HistoryImage_d M A r s k F := by
  obtainₛ P,cut := ⟪i ∈ k | active_sat_l(r,i)⟫
  obtainₛ F,get := ⟪i ∈ P ↦ p | rateRow_sat_l(A,s,k,i,p)⟫
  case total =>
    intro i hi
    have ik := ((cut _).mp hi).1
    obtain_dep ⟨L,I,map⟩ := links _ hk _ ik
    obtain_dep ⟨t,it⟩ := (seq.2.2 _).mp ik
    obtain_dep ⟨v,tv⟩ := nmap_exists_l M zf L t
    obtain_dep ⟨p,key⟩ := (pairs).total I v
    exact ⟨p,L,I,t,v,map,it,tv,key⟩
  case unique =>
    rintro i _ p q ⟨L,I,t,v,a,it,tv,pv⟩ ⟨F,J,u,z,b',iu,uz,qz⟩
    obtain ⟨rfl,rfl⟩ := same_link Z edges a b'
    obtain rfl := seq.2.1.2 _ _ _ it iu
    obtain rfl := nmap_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ tv uz
    exact kpair_unique_l M Z.1 pv qz
  refine ⟨F,?_⟩
  intro I v
  constructor
  · rintro ⟨p,key,pf⟩
    obtain_dep ⟨i,hi,L,J,t,z,map,it,tz,pz⟩ := (get _).mp pf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key pz
    obtain ⟨ik,ri⟩ := (cut _).mp hi
    exact ⟨i,ik,ri,L,t,map,it,tz⟩
  rintro ⟨i,ik,ri,L,t,map,it,tv⟩
  obtain_dep ⟨p,key⟩ := (pairs).total I v
  exact ⟨p,key,(get _).mpr ⟨i,(cut _).mpr ⟨ik,ri⟩,L,I,t,v,map,it,tv,key⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

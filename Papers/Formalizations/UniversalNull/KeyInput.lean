import Formalizations.UniversalNull.SpatialInputs
import Formalizations.UniversalNull.FibreDescent
import Formalizations.UniversalNull.Substage
import Formalizations.UniversalNull.SingleTrack

/-! Local input step for the induction on the number of distinct key fibres. -/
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
open Prefix Forest Insertion
open Support
variable (cart : prod X w P) (fam : Family_d pairs w P X F)
variable {Γ Δ Φ Ψ π Γ₁ Γ₂ Δ₁ Δ₂ G₁ G₂ Q₁ Q₂ : M.Domain}
    {f₁ f₂ f₃ g₁ g₂ g₃ h₁ h₂ h₃ : M.Domain}

section
variable (M : Structure.{u})
set_predicate LocalFixed_d / localFixed_m (w P i D Γ Q) in M :=
  ⟪∀ x, x ∈ Q ↔ x ∈ D ∧ ∀ σ τ, entry_sat_l(σ,τ,Γ) → localOnly_sat_l(w,P,i,σ) → entry_sat_l(x,x,τ)⟫
end

section
variable (Λ : kpair_convention_l.Interpretation M)
/-- A compression witness lives in a full random extension, not in the algebra being moved. -/
set_predicate CompressedBase_d / compressedBase_m (w P F₀ Y L z B R b G Γ) in M using Λ :=
  ⟪BooleanZF.cba_sat_l(Y,L,z) ∧ positivePart_sat_l(Y,L,z,B,R) ∧ labelAction_sat_l(F₀,Y,L,G,Γ) ∧
    ∃ K H A T t W C S c f D V F E k Ψ Φ I J,
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) ∧
      positivePart_sat_l(D,V,z,I,J) ∧ compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ)⟫

/-- Append the data at a chosen key, then pass to that key's fixed algebra.
The graph on the next base is the literal restriction of the lifted one. -/
set_predicate KeyInput_d / keyInput_m (w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₁ R₁ b₁ Γ₂) in M using Λ :=
  ⟪∃ K H A T t W C S c f F E k G₁ j π,
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) ∧
      positivePart_sat_l(D,V,z,I,J) ∧ compresses_sat_l(w,P,B,D,V,Φ,Ψ,I,Γ) ∧
      labelAction_sat_l(F₀,D,V,G₁,Γ₁) ∧ columnMap_sat_l(Y,L,z,D,V,z,f,j) ∧
      BooleanZF.cbh_sat_l(Y,L,z,D,V,z,j) ∧
      (∀ σ γ τ, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,τ,Γ₁) → Insertion.equivariant_sat_l(j,γ,τ)) ∧
      (∀ σ h, entry_sat_l(σ,h,π) → keyChart_sat_l(i,σ,h)) ∧
      spatialLifts_sat_l(w,P,B,R,b,A,T,C,D,V,Γ,Γ₁,π) ∧
      localFixed_sat_l(w,P,i,D,Γ₁,Q) ∧ labelRestriction_sat_l(Q,Γ₁,Γ₂) ∧
      (∀ x ∈ Q, invariantAt_sat_l(w,P,B,R,b,A,T,C,x,i,Γ)) ∧
      ∃ q r, projectSection_sat_l(I,J,B₁,R₁,q,r) ∧ entry_sat_l(C,b₁,q) ∧
        (∀ p x, entry_sat_l(p,x,r) ↔ p ∈ B₁ ∧ Formula.satisfies_extensionalEq_iff_eq(x,p))⟫
end

theoremₛ fixed_by_key (rep : LabelAction_d pairs F D V G Γ)
    (cut : ∀ σ, M.mem σ H ↔ M.mem σ F ∧ LocalOnly_d M w P i σ)
    (sm : LabelAction_d pairs H D V G₁ Γ₁)
    (res : ∀ σ τ, ent σ τ Γ₁ ↔ M.mem σ H ∧ ent σ τ Γ)
    (act : Action_d pairs D V G₁ Q) : LocalFixed_d M w P i D Γ Q := by
  intro x
  rw [act.2.2.2.2 x]
  constructor
  · rintro ⟨hx,fix⟩
    exact ⟨hx, fun σ τ st loc => fix τ (sm.1.output_mem_of_pairMember
      ((res _ _).mpr ⟨(cut _).mpr ⟨rep.1.input_mem_of_pairMember st,loc⟩,st⟩))⟩
  rintro ⟨hx,fix⟩
  refine ⟨hx,?_⟩
  intro τ ht
  obtain_dep ⟨σ,st⟩ := (sm.2.1 _).mp ht
  obtain ⟨hs,st'⟩ := (res _ _).mp st
  exact fix _ _ st' ((cut _).mp hs).2

theoremₛ key_invariant (book : ∀ σ h, ent σ h π → KeyChart_d M i σ h)
    (lifts : SpatialLifts_d pairs w P B R b A T C D V Γ Γ₁ π)
    (localFix : LocalFixed_d M w P i D Γ₁ Q) (hx : M.mem x Q) :
    InvariantAt_d pairs w P B R b A T C x i Γ := by
  intro σ γ sg loc
  obtain_dep ⟨pos,τ,H,h,l,d,st,⟨ρ,a,fix,rev,diag⟩,adm,cf,named,sh⟩ := lifts _ _ sg
  have xx := ((localFix _).mp hx).2 _ _ st loc
  exact ⟨ρ,⟨a,fix,h,l,d,H,adm,fun _ _ _ _ p => (book _ _ sh _ _).mpr p,cf,named,
    ((diag.2.2 _ _).mp xx).2.2⟩,fun p hp v pv => (rev _ _).mpr ⟨pos _ hp _ pv,pv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

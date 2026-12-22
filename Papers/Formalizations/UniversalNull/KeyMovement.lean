import Formalizations.UniversalNull.KeyStep
import Formalizations.UniversalNull.InputConjugacy

/-! Actual action on the generators for a key input. A chart is determined by the label independently of the ground algebra. -/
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
variable {F₀ B₀ R₀ I₀ J₀ Φ₀ Ψ₀ Γ₀ G₀ : M.Domain}
variable (grp : AutGroup_d M X R F₀) (sub : M.MemberSubset F₀ F)
    (rep : LabelAction_d pairs F₀ Y T G Γ) (alg : BooleanZF.Cba_d pairs Y T o)
open RandomInput BooleanZF
variable {Γ₃ G₃ B₂ R₂ b₂ G₄ Γ₄ S₁ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : CompressedBase_d pairs w P F₀ Y L z B R b G Γ)
    (input : KeyInput_d pairs w P F₀ Y L z B R b Γ i D V I J Ψ Φ Γ₁ Q B₀ R₀ b₀ Γ₂)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate InputMotion_d / inputMotion_m (w P B Φ Ψ γ τ h) in M using Λ :=
  ⟪(∀ p ∈ B, ∀ q, entry_sat_l(p,q,γ) → q ∈ B) ∧ Insertion.equivariant_sat_l(Φ,γ,τ) ∧
    (∃ r, RandomInput.twin_sat_l(w,P,h,r)) ∧
    ∀ U W x y, pre_sat_l(P,h,W,U) → entry_sat_l(U,x,Ψ) → entry_sat_l(W,y,Ψ) →
      entry_sat_l(x,y,τ)⟫

include hw py onto base input in
theoremₛ key_movement (sg : ent σ γ Γ) :
    ∃ τ h, ent σ τ Γ₁ ∧ Aut_d M D V D τ ∧ KeyChart_d M i σ h ∧
      InputMotion_d pairs w P B Φ Ψ γ τ h := by
  obtain_dep ⟨alg,pos,_,_⟩ := base
  obtain_dep ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,G₁,j,π,stage,_,_,up,col,_,equ,chart,lifts,_⟩ := input
  obtain_dep ⟨live,τ,N,h,l,d,st,⟨ρ,aut,fix,_,diag⟩,adm,cf,named,sh⟩ := lifts _ _ sg
  have tmp := stage
  obtain_dep ⟨ord,_,top,_,_,names,pool,step,_,_,_,_,_,_,_,reg,_,_,ev,_,ff,_⟩ := tmp
  refine ⟨τ,h,st,label_aut Z up st,chart _ _ sh,live,?_,⟨l,adm.1⟩,?_⟩
  · have compat p x (px : ent p x Φ) : ent p x j := by
      have hp := ff.input_mem_of_pairMember px
      obtain_dep ⟨a,_,pa⟩ := col.1.1.2.2 _ ((pos.1 _).mp hp).1
      exact ff.1.2 _ _ _ (principal_input_column Z alg pos stage col hp pa) px ▸ pa
    exact fun _ _ _ _ pq px qy => equ _ _ _ sg st _ _ _ _ pq (compat _ _ px) (compat _ _ qy)
  intro U W x y pre ux wy
  obtain_dep ⟨_,r,cr,e₁⟩ := (ev.2 _ _).mp ux
  obtain_dep ⟨cl,s,cs,e₂⟩ := (ev.2 _ _).mp wy
  exact diagonal_event Z enum onto ord top names hw py adm.1 cf named ev.1 cs cr cl pre
    pool step aut fix reg diag e₂ e₁

include Z in
theoremₛ chart_unique (ff : fn f P P) (fg : fn g P P)
    (left : KeyChart_d M i σ f) (right : KeyChart_d M i σ g) : f = g :=
  ff.1.1.eq_of_pairMember_iff Z.1 fg.1.1 (fun x y => (left x y).trans (right x y).symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

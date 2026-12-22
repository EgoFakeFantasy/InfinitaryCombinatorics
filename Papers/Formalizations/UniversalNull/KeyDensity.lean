import Formalizations.UniversalNull.EarlyLabels

/-! Taking the local orbit join gives a nonzero fixed event in the very same early range. The induced family of sections is again directed and dense. -/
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
variable {Y' L' B' R' b' G' Γ' D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂' H' : M.Domain}
    (base' : CompressedBase_d pairs w P F₀ Y' L' z B' R' b' G' Γ')
    (input' : KeyInput_d pairs w P F₀ Y' L' z B' R' b' Γ' i D' V' I' J' Ψ' Φ' Γ₁' Q' B₀' R₀' b₀' Γ₂')
    (path : InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g)
variable (grpX : AutGroup_d M X U F₀)
    (sm : PositivePart_d M Q V z B₀ R₀) (sm' : PositivePart_d M Q' V' z B₀' R₀')
open Compression
variable (ff : fn Δ B B') (equ : LabelMap_d M Γ₁ Γ₁' g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y)
    (rule : ∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g)
variable {Ξ Ξ₁ Ξ₂ Λ Θ Ω : M.Domain}
    (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ) (hi : M.mem i w)
    (next : CompressedBase_d pairs w P F₀ Q V z B₀ R₀ b₀ G₂ Γ₂)

include cart input grpX sm in
theoremₛ key_saturate (lift : LiftedSection_d pairs f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂)
    (hp : M.mem p B₀) (hy : M.mem y I) (yp : ent y p V)
    (mem : InLift_d pairs D V z Φ Ψ Δ y) :
    ∃ x v, ent x v f ∧ ent v p R₀ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,part,_,up,_,_,_,_,_,loc,_⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,one,res,_,act⟩ := local_action Z cart grpX up loc
  obtain ⟨yd,nz⟩ := (part.1 _).mp hy
  obtain_dep ⟨v,hv,⟨A,read,sup⟩,least⟩ := orbit_projection Z alg act yd
  have lifted : InLift_d pairs D V z Φ Ψ Δ v := by
    refine lift.2.2 _ mem A v ?_ sup
    intro a ha
    obtain_dep ⟨τ,ht,ya⟩ := (read _).mp ha
    obtain_dep ⟨σ,st⟩ := (one.2.1 _).mp ht
    exact ⟨σ,τ,((res _ _).mp st).2,ya⟩
  have yv := (least v hv).mp (alg.order.refl _ sup.1)
  have vn : v ≠ z := by
    intro eq
    exact nz (alg.order.antisymm _ _ yd alg.bot_mem (eq ▸ yv) (alg.bot_le _ yd))
  have vb := (sm.1 _).mpr ⟨hv,vn⟩
  obtain_dep ⟨x,xv⟩ := (lift.2.1 _).mpr ⟨vb,lifted⟩
  exact ⟨x,v,xv,(sm.2 _ _).mpr ⟨vb,hp,(least p ((sm.1 _).mp hp).1).mpr yp⟩⟩

include hw py onto base input grpX sm hi in
theoremₛ key_old_dense (dense : DenseBases_d pairs w P F₀ z B R Γ Ξ) (hp : M.mem p B₀) :
    ∃ Δ, M.mem Δ Ξ ∧ ∃ y, M.mem y I ∧ ent y p V ∧ InLift_d pairs D V z Φ Ψ Δ y := by
  obtain_dep ⟨K,H,A,T,t,W,C,S,c,f,F,E,k,_,_,_,stage,part,_,_,_,_,_,_,_,loc,_,inv,_⟩ := input
  obtain ⟨pq,nz⟩ := (sm.1 _).mp hp
  have pi := (part.1 _).mpr ⟨((loc _).mp pq).1,nz⟩
  obtain ⟨hb,top⟩ := base_roof Z base
  have early r (hr : M.mem r B) := early_labels Z grpX base.1 base.2.1 base.2.2.1 hb top dense hr
  obtain_dep ⟨Δ,hd,y,hy,yp,mem⟩ := (compression_limit Z enum onto w P B R b K H z A T t W C S
    c f D V F E k Ψ Φ I J Ξ Γ hw py ⟨Y,L,z,base.1,base.2.1⟩ stage part dense.1 early).2
      i hi p pi (inv _ pq)
  exact ⟨Δ,hd,y,hy,((part.2 _ _).mp yp).2.2,mem⟩

include hw py cart fam sub onto base input grpX sm fix hi in
theoremₛ key_dense (dense : DenseBases_d pairs w P F₀ z B R Γ Ξ) :
    ∃ Ξ₁ Λ, DenseBases_d pairs w P F₀ z B₀ R₀ Γ₂ Ξ₁ ∧
      fn Λ Ξ Ξ₁ ∧ (∀ f, M.mem f Ξ₁ ↔ ∃ Δ, ent Δ f Λ) ∧
      ∀ Δ f, ent Δ f Λ → KeyRange_d pairs D V z Φ Ψ B₀ Δ f := by
  obtain_dep ⟨Ξ₁,Λ,dir,ran,ff,law⟩ := collect_key_sections Z dense.1
    (fun Δ hd => lift_section_key Z hw py cart fam sub enum onto base input grpX sm fix hi
      (dense.2.1 _ hd))
  refine ⟨Ξ₁,Λ,⟨dir,?_,?_⟩,ff,ran,fun Δ f df => (law _ _ df).2.1⟩
  · intro f hf
    obtain_dep ⟨Δ,df⟩ := (ran _).mp hf
    exact (law _ _ df).1
  intro p hp
  obtain_dep ⟨Δ,hd,y,hy,yp,mem⟩ := key_old_dense Z hw py enum onto base input grpX sm hi dense hp
  obtain_dep ⟨f,hf,df⟩ := ff.2.2 _ hd
  exact ⟨f,hf,key_saturate Z cart input grpX sm (law _ _ df) hp hy yp mem⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

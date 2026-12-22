import Formalizations.UniversalNull.KeyIdle

/-! An entire subgroup acting trivially on the current key commutes with adjoining the new random input, including the new random sections. -/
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
variable {κ ι ζ Φ₁ Θ₁ Ξ₀ : M.Domain}
    (hgrp : AutGroup_d M X U H) (hsub : M.MemberSubset H F₀)
    (quiet : ∀ σ, M.mem σ H → ∀ x, M.mem x P → Prefix.Point_d M σ i x i x)

variable (M : Structure.{u}) in
set_predicate FixedOn_d / fixedOn_m (H Γ Y E) in M :=
  ⟪∀ x, x ∈ E ↔ x ∈ Y ∧ ∀ σ ∈ H, ∀ γ, entry_sat_l(σ,γ,Γ) → entry_sat_l(x,x,γ)⟫

theoremₛ fixed_on (act : Action_d pairs Y L G E)
    (ran : ∀ g, M.mem g G ↔ ∃ σ, M.mem σ H ∧ ent σ g Γ) : FixedOn_d M H Γ Y E := by
  intro x
  rw [act.2.2.2.2]
  refine ⟨fun ⟨hy,fx⟩ => ⟨hy,fun σ hs γ sg => fx _ ((ran _).mpr ⟨σ,hs,sg⟩)⟩,?_⟩
  rintro ⟨hy,fx⟩
  refine ⟨hy,fun γ hg => ?_⟩
  obtain_dep ⟨σ,hs,sg⟩ := (ran _).mp hg
  exact fx _ hs _ sg

include hw py onto base input hgrp hsub quiet in
theoremₛ key_idle_range :
    ∃ E N, FixedOn_d M H Γ Y E ∧ FixedOn_d M H Γ₁ D N ∧
      IdleGenerated_d pairs B E Φ D V z Ψ N := by
  obtain_dep ⟨G₀,Γ₀,small,res⟩ := sub_labels Z base.2.2.1 hsub
  obtain_dep ⟨E,act⟩ := label_fixed Z hgrp small
  have ran γ : M.mem γ G₀ ↔ ∃ σ, M.mem σ H ∧ ent σ γ Γ := by
    rw [small.2.1]
    exact exists_congr fun σ => res _ _
  have same σ γ τ α (sg : ent σ γ Γ) (st : ent σ τ Γ₁) (hs : M.mem σ H) :=
    key_idle Z hw py enum onto base input sg st (quiet _ hs) (α := α)
  obtain_dep ⟨K,H',A,T,t,W,C,S,c,f,F,E',k,_,_,_,stage,_,_,up,_⟩ := input
  obtain_dep ⟨j,h,col,_,_,lift⟩ := fixed_input Z enum onto w P Y L z B R b K H' z A T t W C S
    c f D V F E' k Ψ Φ hw py base.1 base.2.1 stage
  obtain_dep ⟨G₁,u,N,idle,_,group,fixed,equ,gen⟩ := lift G₀ E (label_group Z hgrp small) act
  refine ⟨E,N,fixed_on Z act ran,?_,input_columns Z base.1 base.2.1 stage col gen⟩
  have stg := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := stg
  have compat p x (px : ent p x Φ) : ent p x j := by
    have hp := ff.input_mem_of_pairMember px
    obtain_dep ⟨a,_,pa⟩ := col.1.1.2.2 _ ((base.2.1.1 _).mp hp).1
    exact ff.1.2 _ _ _ (principal_input_column Z base.1 base.2.1 stage col hp pa) px ▸ pa
  have identify σ γ τ α (hs : M.mem σ H) (sg : ent σ γ Γ) (st : ent σ τ Γ₁)
      (ga : ent γ α u) : τ = α := by
    have ha := idle.1.output_mem_of_pairMember ga
    apply same _ _ _ _ sg st hs (group.1 _ ha)
    · exact fun _ _ _ _ pq px qy => equ _ _ ga _ _ _ _ pq (compat _ _ px) (compat _ _ qy)
    exact fun _ _ ux => ((fixed.2.2.2.2 _).mp (gen.2.2.1 _ _ ux)).2 _ ha
  apply fixed_on Z fixed
  intro α
  rw [idle.2.1]
  constructor
  · rintro ⟨γ,ga⟩
    obtain_dep ⟨σ,hs,sg⟩ := (ran _).mp (idle.1.input_mem_of_pairMember ga)
    obtain_dep ⟨τ,_,st⟩ := up.1.2.2 _ (hsub _ hs)
    exact ⟨σ,hs,identify _ _ _ _ hs sg st ga ▸ st⟩
  rintro ⟨σ,hs,sa⟩
  obtain_dep ⟨γ,_,sg⟩ := base.2.2.1.1.2.2 _ (hsub _ hs)
  obtain_dep ⟨τ,_,gt⟩ := idle.1.2.2 _ ((ran _).mpr ⟨σ,hs,sg⟩)
  exact ⟨γ,(identify _ _ _ _ hs sg sa gt).symm ▸ gt⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

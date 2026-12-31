import Formalizations.UniversalNull.KeyIdleRange
import Formalizations.UniversalNull.SectionStabilizer
import Formalizations.UniversalNull.InputRange

/-! The earlier fixed algebra is recognized inside the next full random algebra. A pointwise stabilizer records exactly the intersection with the next local fixed algebra. -/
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

section
variable (M : Structure.{u})
set_predicate FixedUnder_d / fixedUnder_m (H Γ y) in M :=
  ⟪∀ σ ∈ H, ∀ γ, entry_sat_l(σ,γ,Γ) → entry_sat_l(y,y,γ)⟫

set_predicate Captured_d / captured_m (H Γ B Δ) in M :=
  ⟪∀ y, (∃ x, entry_sat_l(x,y,Δ)) ↔ y ∈ B ∧ fixedUnder_sat_l(H,Γ,y)⟫

set_predicate KeyBlock_d / keyBlock_m (w P X U F₀ K Γ B Δ) in M :=
  ⟪∃ H, autGroup_sat_l(X,U,H) ∧ H ⊆ F₀ ∧
    (∀ σ ∈ H, supportedKeys_sat_l(w,P,K,σ)) ∧ captured_sat_l(H,Γ,B,Δ)⟫
end

include hw py onto base input hgrp hsub quiet in
theoremₛ key_capture (cap : Captured_d M H Γ B Δ) (hd : M.mem y D) :
    InLift_d pairs D V z Φ Ψ Δ y ↔ FixedUnder_d M H Γ₁ y := by
  obtain_dep ⟨E,N,old,new,gen⟩ :=
    key_idle_range Z hw py enum onto base input hgrp hsub quiet
  have fixed p (hp : M.mem p B) : M.mem p E ↔ ∃ a, ent a p Δ := by
    rw [old p,cap p,and_iff_right hp,and_iff_right ((base.2.1.1 _).mp hp).1]
    rfl
  constructor
  · intro mem
    apply (show M.mem y N → FixedUnder_d M H Γ₁ y from fun h => ((new _).mp h).2)
    refine mem N gen.1 ?_ gen.2.2.1
    intro a p x ap px
    have hp := ((cap _).mp ⟨a,ap⟩).1
    exact (gen.2.1 _ hp _ px).mp ((fixed p hp).mpr ⟨a,ap⟩)
  intro hy T closed cols ev
  refine gen.2.2.2 T closed ?_ ev _ ((new _).mpr ⟨hd,hy⟩)
  intro p x hp pe px
  obtain_dep ⟨a,ap⟩ := (fixed p hp).mp pe
  exact cols a p x ap px

include cart grpX in
theoremₛ block_of_tests (up : LabelAction_d pairs F₀ D V G₁ Γ₁) (part : PositivePart_d M D V z I J)
    (ff : fn f B₀ I)
    (tests : ∀ y, (∃ x, ent x y f) ↔ M.mem y I ∧ FixedUnder_d M H Γ₁ y ∧
      ∀ σ τ, ent σ τ Γ₁ → LocalOnly_d M w P i σ → ent y y τ)
    (old : ∀ σ, M.mem σ H → M.mem σ F₀ ∧ SupportedKeys_d M w P K σ)
    (add : ∀ k, M.mem k K₁ ↔ M.mem k K ∨ k = i) :
    KeyBlock_d M w P X U F₀ K₁ Γ₁ I f := by
  obtain_dep ⟨N,grp,cut⟩ := section_stabilizer Z cart grpX up K₁ ff
    (fun y hy => ((part.1 _).mp hy).1)
  refine ⟨N,grp,fun _ h => ((cut _).mp h).1,fun _ h => ((cut _).mp h).2.1,?_⟩
  intro y
  constructor
  · rintro ⟨x,xy⟩
    exact ⟨ff.output_mem_of_pairMember xy,fun _ hs _ st => ((cut _).mp hs).2.2 _ st x y xy⟩
  rintro ⟨hy,fx⟩
  refine (tests _).mpr ⟨hy,?_,?_⟩
  · intro σ hs τ st
    apply fx σ _ τ st
    exact (cut _).mpr ⟨(old _ hs).1,fun k hk out =>
      (old _ hs).2 _ hk (fun a => out ((add _).mpr (.inl a))),
      fun γ sg x r xr => ((tests _).mp ⟨x,xr⟩).2.1 σ hs γ sg⟩
  intro σ τ st loc
  apply fx σ _ τ st
  exact (cut _).mpr ⟨up.1.input_mem_of_pairMember st,fun k hk out =>
    loc _ hk (fun a => out ((add _).mpr (.inr a))),
    fun γ sg x r xr => ((tests _).mp ⟨x,xr⟩).2.2 σ γ sg loc⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

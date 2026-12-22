import Formalizations.UniversalNull.KeyProduct
import Formalizations.UniversalNull.FixedInput

/-! If the spatial label fixes the input key pointwise, its lift is determined by the old motion and the fixed clopen events. -/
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

variable {κ ι ζ : M.Domain}

include hw py onto base input in
theoremₛ key_idle (sg : ent σ γ Γ) (st : ent σ τ Γ₁)
    (quiet : ∀ x, M.mem x P → Prefix.Point_d M σ i x i x)
    (other : Aut_d M D V D α) (equ : Equivariant_d M Φ γ α)
    (cells : ∀ u x, ent u x Ψ → ent x x α) : τ = α := by
  obtain_dep ⟨τ',h,st',aut,chart,live,cols,⟨_,twin⟩,move⟩ :=
    key_movement Z hw py enum onto base input sg
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stage,_,_,up,_⟩ := input
  have eq := up.1.1.2 _ _ _ st' st
  subst τ'
  have gen := stage_generated Z hw py base.1 base.2.1 stage enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,ev,_,ff,_⟩ := stage
  apply rigid_input Z gen alg (complete_motion Z alg aut) (complete_motion Z alg other)
  · intro p x px y xy
    have hp := ff.input_mem_of_pairMember px
    obtain_dep ⟨q,pq⟩ := (label_aut Z base.2.2.1 sg).total _ ((base.2.1.1 _).mp hp).1
    obtain_dep ⟨t,_,qt⟩ := ff.2.2 _ (live _ hp _ pq)
    exact aut.functional _ _ _ (cols _ _ _ _ pq px qt) xy ▸ equ _ _ _ _ pq px qt
  intro u x ux y xy
  obtain_dep ⟨cu,_⟩ := (ev.2 _ _).mp ux
  have id r (hr : M.mem r P) := (chart r r).mpr (quiet _ hr)
  have pre : Pre_d M P h u u := by
    intro r
    exact ⟨fun hr => ⟨cu.1 r hr,r,hr,id _ (cu.1 r hr)⟩,
      fun ⟨hr,a,ha,ra⟩ => twin.1.1.2 _ _ _ ra (id _ hr) ▸ ha⟩
  exact aut.functional _ _ _ (move _ _ _ _ pre ux ux) xy ▸ cells _ _ ux

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

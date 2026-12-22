import Formalizations.UniversalNull.KeyArrow
import Formalizations.UniversalNull.Density
import Formalizations.UniversalNull.InputRange

/-! The next section has the canonical range of fixed lifted events. This range is independent of all choices of representatives. -/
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

include hw py onto base input input' path ff in
theoremₛ key_image (y : M.Domain) :
    InLift_d pairs D' V' z Φ' Ψ' Δ y ↔ ∃ x, ent x y g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,_⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st',_⟩ := input'
  exact in_lift_iff Z hw py st' ⟨Y,L,z,base.1,base.2.1⟩ st path ff enum onto

include hw py onto base input input' path sm sm' ff equ inj rule in
theoremₛ key_range (y : M.Domain) : (∃ x, ent x y f) ↔
    M.mem y B₀' ∧ InLift_d pairs D' V' z Φ' Ψ' Δ y := by
  rw [key_image Z hw py enum onto base input input' path ff]
  constructor
  · rintro ⟨x,xy⟩
    obtain ⟨hx,xg⟩ := (rule _ _).mp xy
    obtain ⟨xq,nx⟩ := (sm.1 x).mp hx
    have yq := (path_fixed Z input input' path.1 inj equ xg).mp xq
    exact ⟨(sm'.1 _).mpr ⟨yq,fun eq => nx (inj _ _ _ (eq ▸ xg) path.1.zero)⟩,x,xg⟩
  rintro ⟨hy,x,xg⟩
  obtain ⟨yq,ny⟩ := (sm'.1 _).mp hy
  have xq := (path_fixed Z input input' path.1 inj equ xg).mpr yq
  refine ⟨x,(rule _ _).mpr ⟨(sm.1 _).mpr ⟨xq,?_⟩,xg⟩⟩
  intro eq
  subst x
  exact ny (path.1.function.1.2 _ _ _ xg path.1.zero)

include hw py onto base input input' path ff equ in
theoremₛ key_orbit_range (hy : InLift_d pairs D' V' z Φ' Ψ' Δ y)
    (orbit : ∀ t, M.mem t A → ∃ σ τ, ent σ τ Γ₁' ∧ ent y t τ) (sup : Bsup_d pairs D' V' A v) :
    InLift_d pairs D' V' z Φ' Ψ' Δ v := by
  have image := key_image Z hw py enum onto base input input' path ff
  obtain_dep ⟨x,xy⟩ := (image _).mp hy
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,_,_,up,_⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st',_,_,up',_⟩ := input'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg',_⟩ := st'
  obtainₛ N,ran := ⟪ranₛ(g)⟫ via path.1.function.1,path.1.function.2.1
  apply (image _).mpr
  apply (ran _).mp
  refine (complete_image Z alg alg' path.1 ran).2.1 A ?_ v sup
  intro t ht
  obtain_dep ⟨σ,τ,st,yt⟩ := orbit _ ht
  obtain_dep ⟨γ,_,sg⟩ := up.1.2.2 _ (up'.1.input_mem_of_pairMember st)
  have aut := label_aut Z up sg
  obtain_dep ⟨u,xu⟩ := aut.total _ (path.1.function.input_mem_of_pairMember xy)
  obtain_dep ⟨v,_,uv⟩ := path.1.function.2.2 _ (aut.domain _ _ xu).2
  have vt := (label_aut Z up' st).functional _ _ _ (equ _ _ _ sg st _ _ _ _ xu xy uv) yt
  exact (ran _).mpr ⟨u,vt ▸ uv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

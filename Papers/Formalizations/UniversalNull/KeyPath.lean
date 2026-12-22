import Formalizations.UniversalNull.MotionPath

/-! The natural path between key inputs intertwines the actions and reflects membership in the local fixed algebras. -/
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

variable (M : Structure.{u}) in
set_predicate LabelMap_d / labelMap_m (Γ Γ' Δ) in M :=
  ⟪∀ σ γ τ, entry_sat_l(σ,γ,Γ) → entry_sat_l(σ,τ,Γ') → Insertion.equivariant_sat_l(Δ,γ,τ)⟫

include hw py onto base input base' input' path in
theoremₛ key_path (equ : LabelMap_d M Γ Γ' Δ) : LabelMap_d M Γ₁ Γ₁' g := by
  have one := input
  have two := input'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stage,_,_,up,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stage',_,_,up',_⟩ := two
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_⟩ := stage'
  intro σ α α' sa sa'
  have hs := up.1.input_mem_of_pairMember sa
  obtain_dep ⟨β,_,sb⟩ := base.2.2.1.1.2.2 _ hs
  obtain_dep ⟨β',_,sb'⟩ := base'.2.2.1.1.2.2 _ hs
  obtain_dep ⟨a,h,sh,aut,chart,first⟩ := key_movement Z hw py enum onto base input sb
  obtain_dep ⟨a',h',sh',aut',chart',last⟩ := key_movement Z hw py enum onto base' input' sb'
  have eq := up.1.1.2 _ _ _ sh sa
  have eq' := up'.1.1.2 _ _ _ sh' sa'
  subst a
  subst a'
  obtain_dep ⟨_,twin⟩ := first.2.2.1
  obtain_dep ⟨_,twin'⟩ := last.2.2.1
  have same := chart_unique Z twin.1 twin'.1 chart chart'
  subst h'
  exact motion_path Z hw py enum onto ⟨Y,L,z,base.1,base.2.1⟩ stage big path aut aut' first last
    (fun p hp => (label_aut Z base.2.2.1 sb).total p ((base.2.1.1 p).mp hp).1)
    (equ _ _ _ sb sb')

include input input' in
theoremₛ path_fixed (hom : Cbh_d pairs D V z D' V' z g)
    (inj : ∀ x y t, ent x t g → ent y t g → x = y) (equ : LabelMap_d M Γ₁ Γ₁' g)
    (xy : ent x y g) : M.mem x Q ↔ M.mem y Q' := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rep,_,_,_,_,_,fix,_⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rep',_,_,_,_,_,fix',_⟩ := input'
  rw [fix x,fix' y,and_iff_right (hom.function.input_mem_of_pairMember xy),
    and_iff_right (hom.function.output_mem_of_pairMember xy)]
  constructor
  · intro inv σ τ st loc
    obtain_dep ⟨γ,_,sg⟩ := rep.1.2.2 _ (rep'.1.input_mem_of_pairMember st)
    exact equ _ _ _ sg st _ _ _ _ (inv _ _ sg loc) xy xy
  intro inv σ γ sg loc
  obtain_dep ⟨τ,_,st⟩ := rep'.1.2.2 _ (rep.1.input_mem_of_pairMember sg)
  have aut := label_aut Z rep sg
  obtain_dep ⟨u,xu⟩ := aut.total x (hom.function.input_mem_of_pairMember xy)
  obtain_dep ⟨v,_,uv⟩ := hom.function.2.2 _ (aut.domain _ _ xu).2
  have vy := (label_aut Z rep' st).functional _ _ _
    (equ _ _ _ sg st _ _ _ _ xu xy uv) (inv _ _ st loc)
  subst v
  exact inj _ _ _ uv xy ▸ xu

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

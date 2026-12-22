import Formalizations.UniversalNull.KeyColumnCut

/-! A pointwise fixed family of conditions remains so under the column map and the restricted action. -/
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

variable {Θ₁ : M.Domain}

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate Motionless_d / motionless_m (W B Γ Θ) in M using Λ :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Θ,W,B) ∧
    ∀ j s, entry_sat_l(j,s,Θ) → ∀ σ τ, entry_sat_l(σ,τ,Γ) → entry_sat_l(s,s,τ)⟫

variable (idle : Motionless_d pairs W B Γ Θ)

include hw py onto base input next idle in
theoremₛ key_side :
    ∃ Θ₁, Motionless_d pairs W B₀ Γ₂ Θ₁ ∧
      ∀ j v, ent j v Θ₁ ↔ ∃ s, ent j s Θ ∧ ent s v Φ := by
  have movement σ γ (sg : ent σ γ Γ) := key_movement Z hw py enum onto base input sg
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,part,_,up,_,_,_,_,_,loc,rest,_⟩ := input
  obtain_dep ⟨_,sec⟩ := stage_columns_section Z st ⟨Y,L,z,base.1,base.2.1⟩ part
  have ff := sec.2.1
  have fixed j s v (js : ent j s Θ) (sv : ent s v Φ) σ τ (st : ent σ τ Γ₁) :
      ent v v τ := by
    obtain_dep ⟨γ,_,sg⟩ := base.2.2.1.1.2.2 _ (up.1.input_mem_of_pairMember st)
    obtain_dep ⟨τ',_,st',_,_,_,eq,_⟩ := movement _ _ sg
    exact up.1.1.2 _ _ _ st' st ▸ eq _ _ _ _ (idle.2 _ _ js _ _ sg) sv sv
  have mem j s v (js : ent j s Θ) (sv : ent s v Φ) : M.mem v Q := by
    have vd := ((part.1 _).mp (ff.output_mem_of_pairMember sv)).1
    exact (loc _).mpr ⟨vd,fun σ τ st _ => fixed _ _ _ js sv σ τ st⟩
  obtainₛ Θ₁,fh,read := ⟪j ∈ W ↦ v ∈ B₀ | ∃ s, entry_sat_l(j,s,Θ) ∧ entry_sat_l(s,v,Φ)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨s,hs,js⟩ := idle.1.2.2 _ hj
    obtain_dep ⟨v,_,sv⟩ := ff.2.2 _ hs
    exact ⟨v,s,js,sv⟩
  case unique =>
    rintro j hj v v' ⟨s,js,sv⟩ ⟨s',js',sv'⟩
    exact ff.1.2 _ _ _ sv (idle.1.1.2 _ _ _ js' js ▸ sv')
  case bound =>
    rintro j v hj ⟨s,js,sv⟩
    exact (next.2.1.1 _).mpr ⟨mem _ _ _ js sv,((part.1 _).mp (ff.output_mem_of_pairMember sv)).2⟩
  refine ⟨Θ₁,⟨fh,?_⟩,?_⟩
  · intro j v jv σ ρ sr
    obtain_dep ⟨_,s,js,sv⟩ := (read _ _).mp jv
    obtain_dep ⟨τ,_,st⟩ := up.1.2.2 _ (next.2.2.1.1.input_mem_of_pairMember sr)
    exact (rest _ _ _ st sr _ _).mpr ⟨mem _ _ _ js sv,fixed _ _ _ js sv σ τ st⟩
  intro j v
  exact ⟨fun h => ((read _ _).mp h).2,fun ⟨s,js,sv⟩ =>
    (read _ _).mpr ⟨idle.1.input_mem_of_pairMember js,s,js,sv⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

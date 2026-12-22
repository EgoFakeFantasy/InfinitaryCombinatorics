import Formalizations.UniversalNull.KeyPath
import Formalizations.UniversalNull.ClosedEmbedding

/-! Passing to one key's fixed algebra transports the complete embedding. The new section is exactly the restriction of the input embedding. -/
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

include cart grpX in
theoremₛ local_action (up : LabelAction_d pairs F₀ D V G Γ)
    (fix : LocalFixed_d M w P i D Γ Q) :
    ∃ H K Λ, AutGroup_d M X U H ∧
      (∀ σ, M.mem σ H ↔ M.mem σ F₀ ∧ LocalOnly_d M w P i σ) ∧
      LabelAction_d pairs H D V K Λ ∧ (∀ σ τ, ent σ τ Λ ↔ M.mem σ H ∧ ent σ τ Γ) ∧
      AutGroup_d M D V K ∧ Action_d pairs D V K Q := by
  obtain_dep ⟨H,grp,cut⟩ := local_labels Z cart grpX i
  obtain_dep ⟨K,Λ,small,res⟩ := sub_labels Z up (H := H) (fun _ h => ((cut _).mp h).1)
  obtain_dep ⟨Q₀,act⟩ := label_fixed Z grp small
  have desc := fixed_by_key Z up cut small res act
  have same := Z.1.eq_of_same_members Q₀ Q fun x => (desc _).trans (fix _).symm
  exact ⟨H,K,Λ,grp,cut,small,res,label_group Z grp small,same ▸ act⟩

theoremₛ restrict_arrow
    (first : LabelAction_d pairs F₀ D V G Γ₁)
    (last : LabelAction_d pairs F₀ D' V' G' Γ₁')
    (first' : LabelAction_d pairs F₀ Q V G₁ Γ₂)
    (one : LabelRestriction_d M Q Γ₁ Γ₂) (two : LabelRestriction_d M Q' Γ₁' Γ₂')
    (equ : LabelMap_d M Γ₁ Γ₁' g) (ff : fn f B₀ B₀')
    (res : ∀ x y, ent x y f → ent x y g)
    (pos : PositivePart_d M Q' V' z B₀' R₀') :
    LabelMap_d M Γ₂ Γ₂' f := by
  intro σ γ τ sg st x y u v xy xu yv
  have hs := first'.1.input_mem_of_pairMember sg
  obtain_dep ⟨a,_,sa⟩ := first.1.2.2 _ hs
  obtain_dep ⟨b,_,sb⟩ := last.1.2.2 _ hs
  exact (two _ _ _ sb st _ _).mpr ⟨((pos.1 _).mp (ff.output_mem_of_pairMember xu)).1,
    equ _ _ _ sa sb _ _ _ _ ((one _ _ _ sa sg _ _).mp xy).2 (res _ _ xu) (res _ _ yv)⟩

include hw py cart onto base input base' input' grpX sm sm' in
theoremₛ key_arrow (first' : LabelAction_d pairs F₀ Q V G₁ Γ₂)
    (ps : ProjectSection_d pairs B' R' B R π Δ) (equ : LabelMap_d M Γ Γ' Δ) :
    ∃ g p f, InputPath_d pairs D V z Φ Ψ D' V' z Φ' Ψ' Δ g ∧
      (∀ x y t, ent x t g → ent y t g → x = y) ∧ LabelMap_d M Γ₁ Γ₁' g ∧
      (∀ x y, ent x y g → (M.mem x Q ↔ M.mem y Q')) ∧
      ProjectSection_d pairs B₀' R₀' B₀ R₀ p f ∧
      (∀ x y, ent x y f ↔ M.mem x B₀ ∧ ent x y g) ∧ LabelMap_d M Γ₂ Γ₂' f := by
  have a := input
  have b := input'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,part,_,up,_,_,_,_,_,fix,one,_⟩ := a
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st',part',_,up',_,_,_,_,_,fix',two,_⟩ := b
  obtain_dep ⟨g,_,_,sq⟩ := stable_random Z hw py enum onto ps.1 st st' part.1 part'.1
  have path := input_path_of_square Z st st' ps.2 sq
  have equiv := key_path Z hw py enum onto base input base' input' path equ
  obtain_dep ⟨_,_,_,_,_,_,_,inj,_⟩ := sq
  have keep x y (xy : ent x y g) := path_fixed Z input input' path.1 inj equiv xy
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg',_⟩ := st'
  obtain_dep ⟨_,_,_,_,_,_,_,_,act⟩ := local_action Z cart grpX up fix
  obtain_dep ⟨_,_,_,_,_,_,_,_,act'⟩ := local_action Z cart grpX up' fix'
  obtain_dep ⟨p,f,leg,read⟩ := closed_section Z alg alg' (fixed_closed Z alg act)
    (fixed_closed Z alg' act') path.1 inj (fun _ _ xy => (keep _ _ xy).mp) sm sm'
  exact ⟨g,p,f,path,inj,equiv,keep,leg,read,restrict_arrow Z up up' first' one two equiv leg.2.1
    (fun _ _ xy => ((read _ _).mp xy).2) sm'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

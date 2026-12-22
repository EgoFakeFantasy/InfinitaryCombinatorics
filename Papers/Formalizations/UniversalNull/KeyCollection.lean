import Formalizations.UniversalNull.KeyLifting
import Formalizations.UniversalNull.CompressionLimit
import YesMetaZFC.SetTheory.CollectionChoice

/-! Collect a directed family of actual sections inside the ground model. Choice is used only after establishing the intrinsic description of each range. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate DenseBases_d / denseBases_m (w P F₀ z B R Γ Ξ) in M using Λ :=
  ⟪directedColumns_sat_l(Ξ) ∧
    (∀ Δ ∈ Ξ, earlierBase_sat_l(w,P,F₀,z,B,R,Γ,Δ)) ∧
    ∀ p ∈ B, ∃ Δ ∈ Ξ, ∃ x y, entry_sat_l(x,y,Δ) ∧ entry_sat_l(y,p,R)⟫

theoremₛ collect_key_sections (dir : DirectedColumns_d M Ξ)
    (existsLift : ∀ Δ, M.mem Δ Ξ → ∃ f, LiftedSection_d pairs f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂) :
    ∃ Ξ₁ Λ, DirectedColumns_d M Ξ₁ ∧
      (∀ f, M.mem f Ξ₁ ↔ ∃ Δ, ent Δ f Λ) ∧ fn Λ Ξ Ξ₁ ∧
      ∀ Δ f, ent Δ f Λ → LiftedSection_d pairs f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂ := by
  let ρ := ((((((((((((Definable.nilEnv w).push Γ₂).push R₀).push B₀).push Γ₁).push Ψ).push Φ).push V).push D).push z).push F₀).push P).push w
  let φ : BinarySchema 12 := {code := closedₛ[liftedSection_m_freeClosed] liftedSection_m}
  have read Δ f : φ.denote ρ Δ f ↔ LiftedSection_d pairs f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂ :=
    readₛ liftedSection_sat_l pairs Z.1 zf ((ρ.push Δ).push f)
  obtain_dep ⟨Y,Λ,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ Ξ (by
    intro Δ hd
    obtain_dep ⟨f,hf⟩ := existsLift Δ hd
    exact ⟨f,(read _ _).mpr hf⟩)
  obtainₛ Ξ₁,ran := ⟪ranₛ(Λ)⟫ via ff.1,ff.2.1
  have lift Δ f (df : ent Δ f Λ) := (read _ _).mp (law _ _ df)
  have get Δ (hd : M.mem Δ Ξ) : ∃ f, M.mem f Ξ₁ ∧ ent Δ f Λ := by
    obtain_dep ⟨f,_,df⟩ := ff.2.2 _ hd
    exact ⟨f,(ran _).mpr ⟨Δ,df⟩,df⟩
  refine ⟨Ξ₁,Λ,?_,ran,⟨ff.1,ff.2.1,get⟩,lift⟩
  intro f hf g hg
  obtain_dep ⟨Δ,df⟩ := (ran _).mp hf
  obtain_dep ⟨Θ,tg⟩ := (ran _).mp hg
  obtain_dep ⟨Ω,ho,first,last⟩ := dir _ (ff.input_mem_of_pairMember df) _ (ff.input_mem_of_pairMember tg)
  obtain_dep ⟨h,hh,oh⟩ := get _ ho
  exact ⟨h,hh,key_range_mono Z (lift _ _ df).2.1 (lift _ _ oh).2.1 first,
    key_range_mono Z (lift _ _ tg).2.1 (lift _ _ oh).2.1 last⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.BlockTests
import Formalizations.UniversalNull.KeyCapture

/-! The singleton input gives the initial fixed image and both families of comparisons in the original random algebra. -/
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
variable {r' ι κ ζ θ θ' ℓ Λ₀ Λ₀' Γ₀' G₀' Θ₁ Λ₁ Ξ' : M.Domain}

include cart input grpX next in
theoremₛ first_block (single : ∀ k, M.mem k K ↔ k = i) :
    ∃ r p Δ, Cbh_d pairs D V z D V z r ∧ M.IsSetBijectionFromTo pairs r D D ∧
      (∀ x y, ent x y r ↔ M.mem x D ∧ y = x) ∧
      ProjectSection_d pairs I J B₀ R₀ p Δ ∧ LabelMap_d M Γ₂ Γ₁ Δ ∧
      KeyBlock_d M w P X U F₀ K Γ₁ I Δ ∧
      ∀ x y, ent x y Δ ↔ M.mem x B₀ ∧ y = x := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,part,_,up,_,_,_,_,_,loc,rest,_,p,Δ,ps,_,id⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨r,aut,unit⟩ := aut_id_l zf D V D
  refine ⟨r,p,Δ,complete_motion Z alg aut,aut_bij_l Z.1 (KP.exists_pair kp) aut,
    unit,ps,?_,?_,id⟩
  · intro σ γ τ sg st a b x y ab ax by'
    obtain rfl := ((id _ _).mp ax).2
    obtain rfl := ((id _ _).mp by').2
    exact ((rest _ _ _ st sg _ _).mp ab).2
  obtain_dep ⟨H,group,cut⟩ := local_labels Z cart grpX i
  refine ⟨H,group,fun σ hs => ((cut _).mp hs).1,?_,?_⟩
  · exact fun σ hs k hk out => ((cut _).mp hs).2 k hk (fun e => out ((single _).mpr e))
  intro x
  constructor
  · rintro ⟨a,ax⟩
    obtain ⟨ha,rfl⟩ := (id _ _).mp ax
    have fix := ((loc _).mp ((next.2.1.1 _).mp ha).1).2
    exact ⟨ps.2.1.output_mem_of_pairMember ax,fun σ hs τ st => fix _ _ st ((cut _).mp hs).2⟩
  rintro ⟨hx,fix⟩
  obtain ⟨hd,nz⟩ := (part.1 _).mp hx
  refine ⟨x,(id _ _).mpr ⟨(next.2.1.1 _).mpr ⟨(loc _).mpr ⟨hd,?_⟩,nz⟩,rfl⟩⟩
  exact fun σ τ st lo => fix _ ((cut _).mpr ⟨up.1.input_mem_of_pairMember st,lo⟩) _ st

include hw py cart fam sub onto base input grpX fix hi next in
theoremₛ first_traces (id : ∀ x y, ent x y Δ ↔ M.mem x B₀ ∧ y = x)
    (unit : ∀ x y, ent x y r ↔ M.mem x D ∧ y = x) :
    TracedBases_d pairs w P F₀ z B R Γ Φ Ψ r D V B₀ R₀ Γ₂ Δ := by
  have src := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,part,_,_,_,_,_,_,_,loc,_⟩ := src
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,ff,_⟩ := st
  have trace θ f (ran : KeyRange_d pairs D V z Φ Ψ B₀ θ f) :
      TracesRange_d pairs D V z Φ Ψ r θ f Δ := by
    intro N closed contains a x y ax xy
    obtain rfl := ((id _ _).mp xy).2
    exact ((ran _).mp ⟨a,ax⟩).2 N closed
      (fun b p u bp pu => contains.1 _ _ _ _ bp pu ((unit _ _).mpr ⟨ff.output_mem_of_pairMember pu,rfl⟩))
      (fun W u wu => contains.2 _ _ _ wu ((unit _ _).mpr ⟨(map.2 _ _ wu).2.1,rfl⟩))
  constructor
  · intro U dense
    obtain_dep ⟨V,T,output,ft,all,law⟩ :=
      key_dense Z hw py cart fam sub enum onto base input grpX next.2.1 fix hi dense
    refine ⟨V,output,?_⟩
    intro t ht
    obtain_dep ⟨a,at'⟩ := (all _).mp ht
    exact ⟨a,ft.input_mem_of_pairMember at',trace _ _ (law _ _ at')⟩
  intro θ W ρ prod
  obtain_dep ⟨e,t,output,rule,cells⟩ :=
    key_product Z hw py cart fam sub enum onto base input grpX fix hi next prod
  refine ⟨e,t,output,trace _ _ rule,?_⟩
  intro a v y av vy
  obtain_dep ⟨p,ap,pv⟩ := (cells _ _).mp av
  exact ⟨p,v,ap,pv,(unit _ _).mpr ⟨ff.output_mem_of_pairMember pv,((id _ _).mp vy).2⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

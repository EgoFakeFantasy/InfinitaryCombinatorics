import Formalizations.UniversalNull.KeySide
import Formalizations.UniversalNull.KeySaturation
import Formalizations.UniversalNull.CompressionProduct
import Formalizations.UniversalNull.EarlyLabels

/-! After taking the local fixed points, the two original factors still generate a dense family of rectangles. The second factor is transported by its own columns. -/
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
set_predicate ProductBases_d / productBases_m (w P F₀ z B R Γ Δ W Θ) in M using Λ :=
  ⟪earlierBase_sat_l(w,P,F₀,z,B,R,Γ,Δ) ∧ motionless_sat_l(W,B,Γ,Θ) ∧
    ∀ r ∈ B, hasRectangle_sat_l(B,R,Δ,Θ,r)⟫

variable (legs : ProductBases_d pairs w P F₀ z B R Γ Δ W Θ)

include hw py onto base input grpX sm hi legs in
theoremₛ key_factors (hp : M.mem p B₀) :
    ∃ j s v a d, ent j s Θ ∧ ent s v Φ ∧ M.mem a D ∧ InLift_d pairs D V z Φ Ψ Δ a ∧
      Meet_d pairs D V a v d ∧ d ≠ z ∧ ent d p V := by
  obtain_dep ⟨⟨Y',L',B',R',b',G',Γ',π,data,ps,eq⟩,idle,dense⟩ := legs
  obtain ⟨hb,top⟩ := base_roof Z base
  have side : FixedSide_d M B R b B' R' b' Δ Γ' Γ Θ := by
    refine ⟨dense,fun j s js => ?_⟩
    have hs := idle.1.output_mem_of_pairMember js
    exact ⟨hs,along_labels Z data grpX base.1 base.2.1 base.2.2.1 hb top eq ps.2.1
      (.inr ⟨hs,idle.2 _ _ js⟩)⟩
  obtain_dep ⟨a',t',_,K',H',A',T',t₀,W',C',S',c',f',D',V',F',E',k',Ψ',Φ',I',J',old,pos,comp⟩ := data
  obtain_dep ⟨K,H,A,T,t,W₁,C,S,c,f,F,E,k,_,_,_,stage,part,_,_,_,_,_,_,_,loc,_,inv,_⟩ := input
  have bs : BooleanStage_d pairs B R := ⟨Y,L,z,base.1,base.2.1⟩
  have bs' : BooleanStage_d pairs B' R' := ⟨Y',L',z,a',t'⟩
  obtain_dep ⟨_,g,q,Ξ,path,leg,rule,rect⟩ := compression_product Z enum onto
    w P B R b K H z A T t W₁ C S c f D V F E k Ψ Φ I J
    B' R' b' K' H' A' T' t₀ W' C' S' c' f' D' V' F' E' k' Ψ' Φ' I' J' π Δ Γ' Γ Θ
    hw py bs stage part bs' old pos ps side comp
  obtain ⟨pq,nz⟩ := (sm.1 _).mp hp
  have pi := (part.1 _).mpr ⟨((loc _).mp pq).1,nz⟩
  obtain_dep ⟨_,sec⟩ := stage_columns_section Z stage bs part
  have st := stage
  obtain_dep ⟨ord,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  exact refine_key_rectangle Z ord alg part sec ps.2.1 idle.1 dense (fun x u xu =>
    ⟨leg.2.1.output_mem_of_pairMember xu,
      (in_lift_iff Z hw py stage bs' old path ps.2.1 enum onto).mpr ⟨x,((rule _ _).mp xu).2⟩⟩)
    (rect i hi p pi (inv _ pq))

include hw py cart fam sub onto base input grpX fix hi next legs in
theoremₛ key_product :
    ∃ f Θ₁, ProductBases_d pairs w P F₀ z B₀ R₀ Γ₂ f W Θ₁ ∧
      KeyRange_d pairs D V z Φ Ψ B₀ Δ f ∧ (∀ j v, ent j v Θ₁ ↔ ∃ s, ent j s Θ ∧ ent s v Φ) := by
  obtain_dep ⟨f,lift⟩ := lift_section_key Z hw py cart fam sub enum onto base input grpX next.2.1 fix hi legs.1
  obtain_dep ⟨Θ₁,idle,rule⟩ := key_side Z hw py enum onto base input next legs.2.1
  refine ⟨f,Θ₁,⟨lift.1,idle,?_⟩,lift.2.1,rule⟩
  intro p hp
  obtain_dep ⟨j,s,v,a,d,js,sv,ha,mem,md,nz,dp⟩ :=
    key_factors Z hw py enum onto base input grpX next.2.1 hi legs hp
  have jv := (rule _ _).mpr ⟨s,js,sv⟩
  exact key_fixed_rectangle Z cart input grpX next.2.1 lift hp ha mem
    (idle.1.output_mem_of_pairMember jv) jv md nz dp

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

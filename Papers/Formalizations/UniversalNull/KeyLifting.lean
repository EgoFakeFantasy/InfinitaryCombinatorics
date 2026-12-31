import Formalizations.UniversalNull.KeyRange
import Formalizations.UniversalNull.KeyStep
import Formalizations.UniversalNull.KeyArrow

/-! Lifting a single early stage. The intrinsic range formula makes directedness independent of the choice of early random presentations. -/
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

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate EarlierBase_d / earlierBase_m (w P F₀ z B R Γ Δ) in M using Λ :=
  ⟪∃ Y L T S b G Γ₀ π, compressedBase_sat_l(w,P,F₀,Y,L,z,T,S,b,G,Γ₀) ∧
    projectSection_sat_l(B,R,T,S,π,Δ) ∧ labelMap_sat_l(Γ₀,Γ,Δ)⟫

set_predicate KeyRange_d / keyRange_m (D V z Φ Ψ B₀ Δ f) in M using Λ :=
  ⟪∀ y, (∃ x, entry_sat_l(x,y,f)) ↔ y ∈ B₀ ∧ inLift_sat_l(D,V,z,Φ,Ψ,Δ,y)⟫

set_predicate LiftedSection_d / liftedSection_m (f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂) bound in M using Λ :=
  ⟪earlierBase_sat_l(w,P,F₀,z,B₀,R₀,Γ₂,f) ∧ keyRange_sat_l(D,V,z,Φ,Ψ,B₀,Δ,f) ∧
    ∀ y, inLift_sat_l(D,V,z,Φ,Ψ,Δ,y) → ∀ A v,
      (∀ t ∈ A, ∃ σ τ, entry_sat_l(σ,τ,Γ₁) ∧ entry_sat_l(y,t,τ)) →
      BooleanZF.bsup_sat_l(D,V,A,v) → inLift_sat_l(D,V,z,Φ,Ψ,Δ,v)⟫
end

include hw py cart fam sub onto base' input' grpX sm' in
theoremₛ lift_section_key (fix : ∀ σ, M.mem σ F₀ → FixesKeys_d M σ)
    (hi : M.mem i w) (early : EarlierBase_d pairs w P F₀ z B' R' Γ' Δ) :
    ∃ f, LiftedSection_d pairs f Δ w P F₀ z D' V' Φ' Ψ' Γ₁' B₀' R₀' Γ₂' := by
  obtain_dep ⟨Y,L,B,R,b,G,Γ,π,ba,ps,le⟩ := early
  obtain_dep ⟨D,V,I,J,Ψ,Φ,Γ₁,Q,B₀,R₀,b₀,G₂,Γ₂,inp,data⟩ :=
    key_step Z enum onto w P X U F F₀ Y L z B R b G Γ hw py cart fam grpX sub fix ba i hi
  obtain_dep ⟨g,p,f,path,inj,equ,_,leg,rule,small⟩ :=
    key_arrow Z hw py cart enum onto ba inp base' input' grpX data.2.1 sm' data.2.2.1 ps le
  exact ⟨f,⟨Q,V,B₀,R₀,b₀,G₂,Γ₂,p,data,leg,small⟩,
    key_range Z hw py enum onto ba inp input' path data.2.1 sm' ps.2.1 equ inj rule,
    fun _ hy _ _ => key_orbit_range Z hw py enum onto ba inp input' path ps.2.1 equ hy⟩

theoremₛ key_range_mono
    (one : KeyRange_d pairs D V z Φ Ψ B₀ Δ f)
    (two : KeyRange_d pairs D V z Φ Ψ B₀ Δ₁ g)
    (incl : ∀ a x, ent a x Δ → ∃ b, ent b x Δ₁) :
    ∀ a x, ent a x f → ∃ b, ent b x g := by
  intro a x ax
  obtain ⟨hx,mem⟩ := (one x).mp ⟨a,ax⟩
  exact (two x).mpr ⟨hx,in_lift_mono Z incl mem⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

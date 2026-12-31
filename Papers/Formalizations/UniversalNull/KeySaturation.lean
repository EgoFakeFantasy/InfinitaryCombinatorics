import Formalizations.UniversalNull.KeyColumnCut
import Formalizations.UniversalNull.Density
import Formalizations.UniversalNull.KeyLifting

/-! Saturate the first factor under the local action while keeping the prescribed second factor. -/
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

include cart input grpX sm in
theoremₛ key_fixed_rectangle (lift : LiftedSection_d pairs f Δ w P F₀ z D V Φ Ψ Γ₁ B₀ R₀ Γ₂)
    (hp : M.mem p B₀) (ha : M.mem a D) (mem : InLift_d pairs D V z Φ Ψ Δ a)
    (hv : M.mem v B₀) (jv : ent j v Θ) (md : Meet_d pairs D V a v d)
    (nz : d ≠ z) (dp : ent d p V) : HasRectangle_d M B₀ R₀ f Θ p := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,st,_,_,up,_,_,_,_,_,loc,_⟩ := input
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,one,res,_,act⟩ := local_action Z cart grpX up loc
  have small x (hx : M.mem x B₀) := ((sm.1 _).mp hx).1
  obtain_dep ⟨y,t,hy,ht,mt,⟨A,read,sup⟩,dt,least⟩ :=
    orbit_meet Z alg act ha (small _ hv) md
  have inside : InLift_d pairs D V z Φ Ψ Δ y := by
    refine lift.2.2 _ mem A y ?_ sup
    intro x hx
    obtain_dep ⟨τ,hτ,ax⟩ := (read _).mp hx
    obtain_dep ⟨σ,st⟩ := (one.2.1 _).mp hτ
    exact ⟨σ,τ,((res _ _).mp st).2,ax⟩
  obtain ⟨ty,tv⟩ := meet_bounds_d pairs alg.order mt
  have nt := positive_above Z alg md.1 nz dt
  have tb := (sm.1 _).mpr ⟨ht,nt⟩
  have yb := (sm.1 _).mpr ⟨hy,positive_above Z alg mt.1 nt ty⟩
  obtain_dep ⟨x,xy⟩ := (lift.2.1 _).mpr ⟨yb,inside⟩
  refine ⟨x,j,y,v,t,xy,jv,tb,(sm.2 _ _).mpr ⟨tb,yb,ty⟩,(sm.2 _ _).mpr ⟨tb,hv,tv⟩,?_⟩
  intro l hl ly lv
  have ld := ((loc _).mp (small _ hl)).1
  have lt := (mt.2 _ ld).mpr ⟨((sm.2 _ _).mp ly).2.2,((sm.2 _ _).mp lv).2.2⟩
  exact (sm.2 _ _).mpr ⟨hl,hp,alg.order.trans _ _ _ ld mt.1 ((loc _).mp (small _ hp)).1
    lt (least _ (small _ hp) dp)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

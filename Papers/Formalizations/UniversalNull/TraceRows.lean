import Formalizations.UniversalNull.FaGrid
import Formalizations.UniversalNull.FaRows
import Formalizations.UniversalNull.MaskedOrder

/-! Realize the projected generic and the countable family of its translates as sets in the larger model. -/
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
open Forest Insertion
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' Q' S' R' : N₁.Domain}
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples
local_alias "im" => image_member_l e inj full
include inj full
variable {Γ : N₁.Domain} {Ξ : M.Domain → Prop}
    (trace : ∀ y, N₁.mem y Γ ↔ ∃ p, Ξ p ∧ e p = y)

include Z Z' trace in
theoremₛ projected_trace (C S k : M.Domain) :
    ∃ Δ, ∀ y, N₁.mem y Δ ↔ ∃ p, projected M C S k Ξ p ∧ e p = y := by
  let s := e S
  let f := e k
  let B := e C
  obtainₛ Δ,cut := ⟪y ∈ B | ∃ u ∈ Γ, ∃ q, entry_sat_l(u,q,f) ∧ entry_sat_l(q,y,s)⟫
  refine ⟨Δ,?_⟩
  intro y
  refine (cut _).trans ⟨?_,?_⟩
  · rintro ⟨yc,u,gu,q,uq,qy⟩
    obtain_dep ⟨p,hp,rfl⟩ := (full _ _).mp yc
    obtain_dep ⟨v,gv,rfl⟩ := (trace _).mp gu
    obtain_dep ⟨a,b,ab,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full (show Entry_d N₁ _ _ (e k) from uq)
    obtain rfl := inj eq
    exact ⟨p,⟨hp,_,b,gv,ab,(edge _ _ _).mpr qy⟩,rfl⟩
  rintro ⟨p,⟨hp,v,b,gv,vb,bp⟩,rfl⟩
  exact ⟨(im).mpr hp,e v,(trace _).mpr ⟨v,gv,rfl⟩,e b,(edge _ _ _).mp vb,(edge _ _ _).mp bp⟩

include Z Z' trace in
theoremₛ translated_rows (w C N : M.Domain) :
    ∃ H, ∀ n, M.mem n w → ∀ p, M.mem p C →
      (Entry_d N₁ (e n) (e p) H ↔ ∃ g x, ent n g N ∧ ent p x g ∧ Ξ x) := by
  let E := e N
  let W := e w
  let B := e C
  obtainₛ A,un := ⟪W ∪ B⟫
  obtainₛ H,_rel,cut := ⟪n,p ∈ A | ∃ g, ∃ x ∈ Γ, entry_sat_l(n,g,E) ∧ entry_sat_l(p,x,g)⟫ using target
  refine ⟨H,?_⟩
  intro n hn p hp
  refine (cut _ _).trans ⟨?_,?_⟩
  · rintro ⟨_,_,g,x,gx,ng,px⟩
    obtain_dep ⟨a,b,ab,eq,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full (show Entry_d N₁ _ _ (e N) from ng)
    obtain rfl := inj eq
    obtain_dep ⟨y,gy,rfl⟩ := (trace _).mp gx
    exact ⟨b,y,ab,(edge _ _ _).mpr px,gy⟩
  rintro ⟨g,x,ng,px,gx⟩
  exact ⟨(un _).mpr (.inl ((im).mpr hn)),(un _).mpr (.inr ((im).mpr hp)),
    e g,e x,(trace _).mpr ⟨x,gx,rfl⟩,(edge _ _ _).mp ng,(edge _ _ _).mp px⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

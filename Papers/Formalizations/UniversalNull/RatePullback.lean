import Formalizations.UniversalNull.LargerRates
import Formalizations.UniversalNull.QuotientRatings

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

omit inj full in
theoremₛ rated_input (rate : Rating_d pairs w C S H) (pr : ent p r H) : M.mem p C := by
  obtain_dep ⟨_,_,_,_,_,_,_,read⟩ := rate
  exact ((read _ _).mp pr).1

include hw in
theoremₛ rating_pullback (oc : Cond_order_d M C S C) (rate : Rating_d pairs w C S H)
    {F' I' : N₁.Domain} (op : Cond_order_d N₁ P' S' P')
    (map : Dmap_d P' S' P' (e C) (e S) (e C) F')
    (sectionLaw : ∀ p x, N₁.mem p (e C) → Entry_d N₁ p x I' → Entry_d N₁ x p F') :
    ∃ K, Rating_d target (e w) P' S' K ∧ Agrees_d N₁ (e H) I' K := by
  have ord := image_cond_order_l kp Z'.1 e inj full oc
  obtain_dep ⟨J,larger,agree⟩ := larger_rating Z hw Z' e inj full oc rate
  obtain_dep ⟨K,new,law⟩ := pull_rating Z' op ord map larger
  refine ⟨K,new,?_⟩
  intro p x r px pr
  obtain_dep ⟨q,t,qt,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 e inj full pr
  have hq := (im).mpr (rated_input Z rate qt)
  have xq := sectionLaw _ _ hq px
  obtain_dep ⟨s,qs⟩ := rating_total Z' ord larger hq
  exact ⟨s,(law _ _ xq _).mpr qs,agree _ _ _ qt qs⟩

omit inj in
include Z' in
theoremₛ image_fibre {B : Type u} (j : B → M.Domain) (ι : B → N₁.Domain) (mem : B → Prop)
    (same : ∀ x, e (j x) = ι x)
    (src : ∀ y, M.mem y C ↔ ∃ x, mem x ∧ j x = y)
    (dst : ∀ y, N₁.mem y P' ↔ ∃ x, mem x ∧ ι x = y) : e C = P' := by
  apply Z'.1.eq_of_same_members
  intro y
  refine (full _ _).trans (Iff.trans ?_ (dst y).symm)
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (src _).mp ha
    exact ⟨x,hx,(same x).symm⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨j x,(src _).mpr ⟨x,hx,rfl⟩,same x⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

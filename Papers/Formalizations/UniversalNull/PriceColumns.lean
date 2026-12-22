import Formalizations.UniversalNull.CohenVertex
import Formalizations.UniversalNull.PositivePresentation
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.ColumnHom

/-! Identify the completed base with the original algebra and compare both column maps on every condition. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)

open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support
variable (src : Cba_d pairs Y L o) (pos : PositivePart_d M Y L o B R)
open Samples.Average

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate PriceColumns_d / priceColumns_m (Y L o B R K H z D V F Φ δ j) in M using Λ₀ :=
  ⟪BooleanZF.cbh_sat_l(K,H,z,Y,L,o,δ) ∧ BooleanZF.cbh_sat_l(Y,L,o,D,V,z,j) ∧
    (∀ x y t, entry_sat_l(x,t,j) → entry_sat_l(y,t,j) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ p x, entry_sat_l(p,x,j) ↔ ∃ U, entry_sat_l(U,p,δ) ∧ entry_sat_l(U,x,F)) ∧
    (∀ p ∈ B, ∃ U, rpr_sat_l(B,R,B,p,U) ∧ entry_sat_l(U,p,δ)) ∧
    (∀ p ∈ B, ∀ x, entry_sat_l(p,x,Φ) ↔ entry_sat_l(p,x,j))⟫

include src pos stage in
theoremₛ price_columns : ∃ δ j, PriceColumns_d pairs Y L o B R K H z D V F Φ δ j := by
  obtain_dep ⟨_,_,_,reg,ba,_,_,_,_,_,_,_,_,_,_,_,_,emb,_,_,_,_,read⟩ := stage
  obtain_dep ⟨π,iso,raw,ord⟩ := identify_part Z src pos reg
  obtainₛ δ,inv,rev := ⟪invₛ(π)⟫ via iso
  have back := ba.order_iso_l pairs src.toBoolean_d inv
    (fun _ _ _ _ u v => ord _ _ _ _ ((rev _ _).mp u) ((rev _ _).mp v))
  have first := src.order_iso_l pairs ba.toBoolean_d iso
    (fun _ _ _ _ u v => (ord _ _ _ _ u v).symm)
  obtain_dep ⟨j,fj,comp⟩ := compose_graph Z first emb.1
  have root p (hp : M.mem p B) : ∃ U, Rpr_d B R B p U ∧ ent p U π := by
    have pk := ((pos.1 _).mp hp).1
    obtain_dep ⟨U,hu,pu⟩ := iso.1.1.2.2 p pk
    have cut := ((raw p U).mp pu).2
    refine ⟨U,⟨(reg.1 _).mp hu,(cut _).mpr ⟨hp,src.order.refl _ pk⟩,?_⟩,pu⟩
    intro W ow pw q qu
    obtain ⟨qb,qp⟩ := (cut _).mp qu
    exact ow.2.1 _ _ hp ⟨qb,Insertion.proper Z qb,(pos.2 _ _).mpr ⟨qb,hp,qp⟩⟩ pw
  refine ⟨δ,j,back,compose_complete Z first emb.1 comp fj,fun _ _ _ =>
    compose_mono comp iso.1.2 emb.2.2.1,?_,?_,?_⟩
  · intro p x
    exact (comp p x).trans ⟨fun ⟨U,pu,ux⟩ => ⟨U,(rev _ _).mpr pu,ux⟩,
      fun ⟨U,up,ux⟩ => ⟨U,(rev _ _).mp up,ux⟩⟩
  · intro p hp
    obtain_dep ⟨U,ru,pu⟩ := root p hp
    exact ⟨U,ru,(rev _ _).mpr pu⟩
  intro p hp x
  obtain_dep ⟨U,ru,pu⟩ := root p hp
  constructor
  · intro px
    obtain_dep ⟨_,W,rw',wx⟩ := (read _ _).mp px
    exact (comp _ _).mpr ⟨U,pu,rw'.unique_l zf ru ▸ wx⟩
  intro px
  obtain_dep ⟨W,pw,wx⟩ := (comp _ _).mp px
  exact (read _ _).mpr ⟨hp,U,ru,iso.1.1.1.2 _ _ _ pw pu ▸ wx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

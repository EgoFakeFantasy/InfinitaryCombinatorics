import Formalizations.UniversalNull.FullChart
import Formalizations.UniversalNull.CompressionLoss

/-! Every positive event meets a ground tube at each prescribed internal length. No positive clopen subset of the event is required. -/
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
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}
open Prefix Support

include Z hw in
theoremₛ finite_tubes (P : M.Domain) (hn : M.mem n w) :
    ∃ G, fin G ∧ (∀ U, M.mem U G → ∃ a, Tube_d M P n a U) ∧
      ∀ x, M.mem x P → ∃ U, M.mem U G ∧ M.mem x U := by
  obtainₛ A,pa := ⟪𝒫(n)⟫
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ G,cut := ⟪U ∈ Q | ∃ a ∈ A, CantorMass.tube_sat_l(P,n,a,U)⟫
  obtainₛ f,ff,read := ⟪a ∈ A ↦ U ∈ G | CantorMass.tube_sat_l(P,n,a,U)⟫ using pairs
  case total => exact fun a _ => tube Z P n a
  case unique =>
    intro _ _ U W x y
    exact Z.1.eq_of_same_members U W (fun t => (x t).trans (y t).symm)
  case bound =>
    intro a U ha cap
    exact (cut U).mpr ⟨(pq U).mpr (fun i h => ((cap i).mp h).1),a,ha,cap⟩
  refine ⟨G,ZF.finite_image_l pairs zf hw (small_words Z hw hn pa) ff ?_,?_,?_⟩
  · intro U hu
    obtain_dep ⟨_,a,ha,cap⟩ := (cut _).mp hu
    exact ⟨a,ha,(read _ _).mpr ⟨ha,cap⟩⟩
  · intro U hu
    obtain_dep ⟨_,a,_,cap⟩ := (cut _).mp hu
    exact ⟨a,cap⟩
  intro x hx
  obtainₛ a,mask := ⟪i ∈ n | i ∈ x⟫
  have ha := (pa a).mpr (fun _ hi => ((mask _).mp hi).1)
  obtain_dep ⟨U,hu,au⟩ := ff.2.2 _ ha
  exact ⟨U,hu,(((read _ _).mp au).2 x).mpr
    ⟨hx,fun i hi => (mask i).trans (and_iff_right hi)⟩⟩

include hw py onto stage part in
theoremₛ fine_tube (hx : M.mem X D) (nz : X ≠ z) (hn : M.mem n w) :
    ∃ a U u d, Tube_d M P n a U ∧ ent U u Ψ ∧ Meet_d pairs D V u X d ∧ d ≠ z := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  obtain_dep ⟨v,hv,pv⟩ := cm.1 _ (CantorMass.full hw P)
  obtain_dep ⟨G,fg,cls,cov⟩ := finite_tubes Z hw P hn
  obtain_dep ⟨y,neg⟩ := ba.imp _ _ hx ba.bot_mem
  by_contra no
  have vy : ent v y V := by
    apply (cm.2 _ _ pv).2.2.2.2 G fg _ cov y neg.1
    · intro U hu u uu
      obtain_dep ⟨a,cap⟩ := cls U hu
      apply (neg.2 u (cm.2 _ _ uu).2.1).mpr
      intro d cut
      have eq : d = z := Classical.byContradiction (fun dn => no ⟨a,U,u,d,cap,uu,cut,dn⟩)
      rw [eq]
      exact ba.order.refl _ ba.bot_mem
    intro U hu
    obtain_dep ⟨_,cap⟩ := cls U hu
    exact clopen_tube hn cap
  exact nz (ba.toBoolean_d.disjoint_l pairs hx hx neg (ba.order.refl _ hx)
    (ba.order.trans _ _ _ hx hv neg.1 (full_clopen_column Z hw py enum onto stage part pv hx) vy))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

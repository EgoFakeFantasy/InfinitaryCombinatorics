import Formalizations.UniversalNull.CompleteEqualizer
import Formalizations.UniversalNull.CompleteCompose
import Formalizations.UniversalNull.PrefixChart
import Formalizations.UniversalNull.OmittedBits

/-! The change of variables fixes the entire old complete subalgebra. Every old regular open is the supremum of its principal columns. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
variable (adm : Admissible_d pairs w P h l)
variable {χ A' : M.Domain} (chart : PrefixChart_d pairs w P n a U h l A' g) (ha : M.mem a P)

include stage in
theoremₛ change_columns (hom : Cbh_d pairs D V z D V z χ)
    (keep : ∀ p x, ent p x Φ → ent x x χ) (xy : ent x y F) : ent y y χ := by
  obtain_dep ⟨_,_,_,base,_,_,_,_,_,_,_,_,_,_,_,_,ba,emb,_,_,ff,_,read⟩ := stage
  obtain_dep ⟨G,fg,comp⟩ := compose_graph Z emb.1 hom
  obtain_dep ⟨Q,old,eq⟩ := complete_equalizer Z ba emb.1 (compose_complete Z emb.1 hom comp fg)
  have hx := emb.1.function.input_mem_of_pairMember xy
  have op := (base.1 x).mp hx
  obtainₛ U,cut := ⟪a ∈ K | ∃ p ∈ x, rpr_sat_l(B,R,B,p,a)⟫ using pairs
  have sub : M.MemberSubset U Q := by
    intro a ha
    obtain_dep ⟨hk,p,hp,pr⟩ := (cut _).mp ha
    refine (eq _).mpr ⟨hk,?_⟩
    intro d ad
    exact (comp _ _).mpr ⟨d,ad,keep p d ((read _ _).mpr ⟨(op.1 _ hp).1,a,pr,ad⟩)⟩
  have sup : Bsup_d pairs K H U x := by
    refine ⟨hx,?_,?_⟩
    · intro a ha
      obtain_dep ⟨hk,p,hp,pr⟩ := (cut _).mp ha
      exact (base.2.2 _ _).mpr ⟨hk,hx,pr.2.2 _ op hp⟩
    intro v hv upper
    refine (base.2.2 _ _).mpr ⟨hx,hv,?_⟩
    intro p hp
    obtain_dep ⟨d,_,pd⟩ := ff.2.2 _ (op.1 _ hp).1
    obtain_dep ⟨_,a,pr,ad⟩ := (read _ _).mp pd
    have au := (cut _).mpr ⟨emb.1.function.input_mem_of_pairMember ad,p,hp,pr⟩
    exact ((base.2.2 _ _).mp (upper _ au)).2.2 _ pr.2.1
  have xq := old.2.1 U sub _ sup
  obtain_dep ⟨v,xv,vy⟩ := (comp _ _).mp (((eq _).mp xq).2 y xy)
  exact emb.1.function.1.2 _ _ _ xv xy ▸ vy

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.PrefixRestriction
import Formalizations.UniversalNull.DiagonalEvent
import Formalizations.UniversalNull.DiagonalLift

/-! Use the inverse spatial name and the identity on the base to obtain contravariant pullback on the entire two-step completion. -/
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
open Forest Insertion Samples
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

include hw py onto stage adm in
theoremₛ spatial_pullback :
    ∃ τ, Cbh_d pairs D V z D V z τ ∧ M.IsSetBijectionFromTo pairs τ D D ∧
      (∀ p x, ent p x Φ → ent x x τ) ∧
      ∀ Y X y x, Pre_d M P h Y X → ent Y y Ψ → ent X x Ψ → ent y x τ := by
  obtain_dep ⟨ord,hb,top,_,_,names,pool,step,big,_,_,_,_,_,coord,reg,ba,emb,ev,cm,_,_,read⟩ := stage
  have back : Admissible_d pairs w P l h := ⟨swap_twin Z adm.1,adm.2.2,adm.2.1⟩
  obtain_dep ⟨d,H',cf,_,named⟩ := spatial_name Z enum onto ord top names hw py back hb
  have motion := spatial_motion Z enum onto ord names named
  obtain_dep ⟨i,aut,unit⟩ := aut_id_l zf B R B
  obtain_dep ⟨τ,diag⟩ := diagonal_lift Z enum onto ord top names pool step aut motion big reg
  refine ⟨τ,ba.order_iso_l pairs ba.toBoolean_d diag.1
    (fun _ _ _ _ ax by' => (diag.2.1 _ _ _ _ ax by').symm),diag.1,?_,?_⟩
  · intro p x px
    obtain_dep ⟨_,a,_,ax⟩ := (read _ _).mp px
    have hx := emb.1.function.output_mem_of_pairMember ax
    have test {c p s} (hc : M.mem c C) (key : KPair_d M c p s) : M.mem c x ↔ M.mem p a := by
      refine (((emb.2.1 _ _).mp ax).2 c).trans
        ⟨?_,fun ha => ⟨hc,Insertion.proper Z hc,p,(coord _ _).mpr ⟨hc,s,key⟩,ha⟩⟩
      rintro ⟨_,_,q,cq,qa⟩
      obtain_dep ⟨_,t,pair⟩ := (coord _ _).mp cq
      exact (kpair_injective_l M pair key).1 ▸ qa
    refine (diag.2.2 x x).mpr ⟨hx,hx,?_⟩
    rintro v u ⟨hv,hu,r,s,q,t,_,vr,uq,rq,_⟩
    obtain rfl := ((unit _ _).mp rq).2
    exact (test hv vr).trans (test hu uq).symm
  intro Y X y x pre yy xx
  have rev := twin_pre Z adm.1 (cm.2 _ _ yy).1.1 pre
  obtain_dep ⟨_,r,cr,e₁⟩ := (ev.2 _ _).mp yy
  obtain_dep ⟨cl,s,cs,e₂⟩ := (ev.2 _ _).mp xx
  exact diagonal_event Z enum onto ord top names hw py back.1 cf named ev.1 cs cr cl rev
    pool step aut ((unit _ _).mpr ⟨hb,rfl⟩) reg diag e₂ e₁

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

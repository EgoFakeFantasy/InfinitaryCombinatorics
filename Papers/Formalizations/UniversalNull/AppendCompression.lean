import Formalizations.UniversalNull.TailSwap
import Formalizations.UniversalNull.MotionMajority
import Formalizations.UniversalNull.LocalCompression
import Formalizations.UniversalNull.ForestColumns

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

include hw py onto bs stage part stage₂ part₂ in
/-- Apply the old compression on any region whose supported moves fix
the chosen test box pointwise in the appended input. -/
theoremₛ append_compression (hx : M.mem X I) (hi : M.mem i w)
    (cu : Clopen_d M w P U) (box : DyadicBox_d M w P H₁)
    (high : ∀ r, M.mem r B → ent r q R → HasMajority_d M B R b w X H₁ r)
    (lift : ∀ σ γ, ent σ γ Γ₁ → SupportedAt_d M w P i U σ →
      (∀ p, ent q p γ → M.mem p B) ∧
      ∃ τ H' h l d, ent σ τ Γ₂ ∧ IdleMotion_d pairs B R b C H' D V γ τ ∧
        Admissible_d pairs w P h l ∧ Check_d M b h d ∧ NamedSpatial_d M B R A T d H' ∧
        ∀ x, M.mem x H₁ → ent x x h)
    (source : CompressAt_d pairs w P D V Φ Ψ I Γ₁ q i U δ) :
    CompressAt_d pairs w P D₂ V₂ Φ₂ Ψ₂ I₂ Γ₂ X i U δ := by
  obtain_dep ⟨m,hm,L,O,o,e,Γ,small,lay,grid,kept,restricted,u,hu,hits⟩ := source
  have temp := kept
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,⟨V',hv⟩,tiles⟩ := temp
  obtain_dep ⟨a,ha,_⟩ := tiles _ hv
  obtain_dep ⟨h,channel⟩ := sample_channel Z grid ha grid.2.1
  obtain_dep ⟨l,split⟩ := channel_complement Z grid ha channel
  obtain_dep ⟨_,_,dec⟩ := cu.2
  obtain_dep ⟨Y,_,key⟩ := select_clopen Z hi cu dec
  obtain_dep ⟨Γ',cut⟩ := local_graph Z w P Y Γ₂
  refine ⟨m,hm,L,O,o,e,Γ',small,lay,grid,kept,?_,?_⟩
  · intro σ τ st
    obtain ⟨edge,idle⟩ := (cut _ _).mp st
    exact ⟨edge,fun k hk z hz miss => idle k hk z hz fun h => miss ((key _ _).mp h)⟩
  apply tail_swap Z hw py enum onto bs stage part stage₂ split part₂ box _ hu hits
  intro σ γ p sg qp
  obtain ⟨base,supp⟩ := restricted _ _ sg
  obtain_dep ⟨inside,τ,H',f',g',d,st,motion,adm,cf,named,fix⟩ := lift _ _ base supp
  have edge := (cut _ _).mpr ⟨st,fun k hk x xp miss =>
    supp k hk x xp fun h => miss ((key _ _).mpr h)⟩
  obtain_dep ⟨X',xx,hx',maj⟩ := motion_majority Z hw py enum onto stage part hx (box_clopen box)
    high (inside p qp) qp motion adm cf named fix
  exact ⟨τ,X',edge,xx,hx',maj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

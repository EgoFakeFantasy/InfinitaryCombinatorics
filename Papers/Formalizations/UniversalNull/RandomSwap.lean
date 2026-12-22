import Formalizations.UniversalNull.SingleTrack
import Formalizations.UniversalNull.InputPath

/-! Interchange the two full random inputs by packing in opposite orders.
The vertical path acts on all elements of the first completion. -/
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

include hw py onto bs stage part stage₂ split in
theoremₛ random_swap :
    ∃ g s, InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g ∧
      Cbh_d pairs D₂ V₂ z D₂ V₂ z s ∧ M.IsSetBijectionFromTo pairs s D₂ D₂ ∧
      (∀ x y v, ent x y g → ent x v Φ₂ → ent y v s) ∧
      (∀ U i u v, ent U i Ψ → ent i u Φ₂ → ent U v Ψ₂ → ent u v s) := by
  have flip : BitSplit_d pairs w l h :=
    ⟨split.2.1,split.1,fun i j k ik jk => split.2.2.1 j i k jk ik,fun _ a => (split.2.2.2 _ a).symm⟩
  have pack := random_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ
    I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂
  obtain_dep ⟨r,hom,bij,act⟩ := pack h l hw py bs stage part stage₂ split
  obtain_dep ⟨t',hom',bij',act'⟩ := pack l h hw py bs stage part stage₂ flip
  obtain_dep ⟨G,track⟩ := single_track Z hw py enum onto bs stage flip
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₂,_,_,map₂,cols,_⟩ := two
  obtain_dep ⟨a,ha,inv,rev⟩ := inverse_complete Z ba ba₂ hom bij
  obtain_dep ⟨s,fs,rule⟩ := compose_graph Z ha hom'
  obtain_dep ⟨g,fg,chain⟩ := compose_graph Z track.1 hom
  have through {x u v} (xu : ent x u r) (xv : ent x v t') : ent u v s :=
    (rule _ _).mpr ⟨x,(rev _ _).mpr xu,xv⟩
  refine ⟨g,s,⟨compose_complete Z track.1 hom chain fg,?_,?_⟩,
    compose_complete Z ha hom' rule fs,⟨⟨fs,?_⟩,?_⟩,?_,?_⟩
  · intro p x px
    obtain_dep ⟨u,_,xu⟩ := cols.2.2 _ ((positive_columns Z stage part).output_mem_of_pairMember px)
    exact ⟨x,u,px,xu,(chain _ _).mpr ⟨x,track.2.2.1 _ _ px,act.1 _ _ _ px xu⟩⟩
  · intro U x ux
    obtain_dep ⟨Y,pre⟩ := bit_pull Z w P l U
    have cu := (map.2 _ _ ux).1
    obtain_dep ⟨j,_,yj⟩ := map.1 _ (bit_clopen Z hw py split.2.1.1 pre cu)
    obtain_dep ⟨u,_,uu⟩ := map₂.1 _ cu
    exact ⟨u,uu,(chain _ _).mpr ⟨j,track.2.2.2 _ _ _ _ pre ux yj,act.2.2 _ _ _ _ pre uu yj⟩⟩
  · intro x y v xv yv
    obtain_dep ⟨i,xi,iv⟩ := (rule _ _).mp xv
    obtain_dep ⟨j,yj,jv⟩ := (rule _ _).mp yv
    exact inv.1.2 _ _ _ xi (bij'.1.2 _ _ _ jv iv ▸ yj)
  · intro v hv
    obtain_dep ⟨i,hi,iv⟩ := bij'.2 _ hv
    obtain_dep ⟨u,hu,iu⟩ := hom.function.2.2 _ hi
    exact ⟨u,hu,through iu iv⟩
  · intro x y v xy xv
    obtain_dep ⟨j,xj,jy⟩ := (chain _ _).mp xy
    exact through jy (track_in_split Z hw py enum onto bs stage part stage₂ flip hom' bij' act'
      track _ _ _ xj xv)
  intro U i u v ui iu uv
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P h U
  obtain_dep ⟨j,_,yj⟩ := map.1 _ (bit_clopen Z hw py split.1.1 pre (map.2 _ _ ui).1)
  exact through (act.2.1 _ _ _ _ _ pre ui yj iu) (act'.2.2 _ _ _ _ pre uv yj)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

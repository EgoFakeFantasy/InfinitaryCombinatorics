import Formalizations.UniversalNull.TapeGeneration
import Formalizations.UniversalNull.SliceTransfer
import Formalizations.UniversalNull.CompleteEqualizer

/-! Intertwining on columns and single-tape events determines the action on the whole interval. The comparison uses two unital complete maps into the interval. -/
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
    (mono : M.IsSetInjectionFromTo pairs g w w)
variable {ρ₀ Γ₃ Γ₄ Θ₀ Δ₀ Δ₂ Ξ Ω₄ Ω₅ : M.Domain}
    (track : TrackMap_d pairs w P g D V z Φ Ψ G) (slice : BitSlice_d M w P g U) (us : ent U s Ψ)
variable (iso : SliceMap_d pairs D V z s G N ρ₀ L) (ba : Cba_d pairs D V z)

include iso track in
theoremₛ slice_equalizer (src : Cbh_d pairs D V z D V z δ)
    (dst : Cbh_d pairs D V z D V z β) (fixed : ent s s β) :
    ∃ Q, Old_d pairs D V z Q ∧ ∀ p q u v,
      ent p q δ → ent p u L → ent q v L → (M.mem p Q ↔ ent u v β) := by
  obtain ⟨alg,proj,_,graph,hom,_,square⟩ := iso
  obtain_dep ⟨r,fr,first⟩ := compose_graph Z track.1 dst
  have hr := compose_complete Z track.1 dst first fr
  obtain_dep ⟨k,fk,second⟩ := compose_graph Z hr proj
  have hk := compose_complete Z hr proj second fk
  obtain_dep ⟨j,fj,last⟩ := compose_graph Z src hom
  have hj := compose_complete Z src hom last fj
  obtain_dep ⟨Q,closed,read⟩ := complete_equalizer Z alg hj hk
  refine ⟨Q,closed,?_⟩
  intro p q u v pq pu qv
  obtain_dep ⟨a,pa,au⟩ := (square _ _).mp pu
  have cut := ((graph _ _).mp au).2
  obtain_dep ⟨b,hb,ab⟩ := dst.function.2.2 _ (track.1.function.output_mem_of_pairMember pa)
  obtain_dep ⟨t,_,ut⟩ := dst.function.2.2 _ cut.1
  have bt := (graph _ _).mpr ⟨hb,dst.meet _ _ _ _ _ _ ab fixed ut cut⟩
  have pt := (second _ _).mpr ⟨b,(first _ _).mpr ⟨a,pa,ab⟩,bt⟩
  have pv := (last _ _).mpr ⟨q,pq,qv⟩
  refine ⟨fun h => fk.1.2 _ _ _ pt (((read _).mp h).2 _ pv) ▸ ut,?_⟩
  intro uv
  have ev := dst.function.1.2 _ _ _ ut uv
  exact (read _).mpr ⟨fj.input_mem_of_pairMember pv,fun _ px =>
    (ev.trans (fj.1.2 _ _ _ pv px)) ▸ pt⟩

include iso track in
theoremₛ slice_intertwine (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ)
    (src : Cbh_d pairs D V z D V z δ) (dst : Cbh_d pairs D V z D V z β)
    (fixed : ent s s β)
    (cols : ∀ p x, ent p x Φ → ∃ y a b, ent x y δ ∧ ent x a L ∧ ent y b L ∧ ent a b β)
    (events : ∀ i, M.mem i Ω → ∀ h, Channel_d pairs w Ω₀ w i h →
      ∀ X Y x, Clopen_d M w P X → BitPull_d M w P h X Y → ent Y x Ψ →
        ∃ y a b, ent x y δ ∧ ent x a L ∧ ent y b L ∧ ent a b β) :
    Equivariant_d M L δ β := by
  obtain_dep ⟨Q,closed,read⟩ := slice_equalizer Z track iso src dst fixed
  have all : M.MemberSubset D Q := by
    refine gen Q closed ?_ ?_
    · intro p x px
      obtain_dep ⟨y,a,b,xy,xa,yb,ab⟩ := cols _ _ px
      exact (read _ _ _ _ xy xa yb).mpr ab
    intro i hi h ch X Y x cx pull yx
    obtain_dep ⟨y,a,b,xy,xa,yb,ab⟩ := events _ hi _ ch _ _ _ cx pull yx
    exact (read _ _ _ _ xy xa yb).mpr ab
  exact fun _ _ _ _ pq pu qv =>
    (read _ _ _ _ pq pu qv).mp (all _ (src.function.input_mem_of_pairMember pq))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.SingleTrack
import Formalizations.UniversalNull.OtherTracks
import Formalizations.UniversalNull.EmbeddingFactor
import Formalizations.UniversalNull.InputRange
import Formalizations.UniversalNull.SampleChannels

/-! An arbitrary injection of the bit positions induces a complete embedding, even if its complement is finite or empty. Factor through two maps with an infinite reserve. -/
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

include hw in
theoremₛ reserve_tracks (small : fin Ω) (hi : M.mem i Ω) :
    ∃ h l, BitSplit_d pairs w h l := by
  obtain_dep ⟨J,o,e,grid⟩ := bits Z hw small
  obtain_dep ⟨h,one⟩ := sample_channel Z grid hi grid.2.1
  exact ⟨h,channel_complement Z grid hi one⟩

include mono split in
theoremₛ reserve_composite :
    ∃ m n, BitSplit_d pairs w m n ∧ Composite_d M g h m := by
  obtainₛ m,fm,read := ⟪h ∘ g⟫ via mono.1,split.1.1
  have comp : Composite_d M g h m := fun i j => (read _ _).trans
    ⟨And.right,fun ⟨a,ia,aj⟩ => ⟨mono.1.input_mem_of_pairMember ia,a,ia,aj⟩⟩
  have im : M.IsSetInjectionFromTo pairs m w w := by
    refine ⟨fm,?_⟩
    intro i j k ik jk
    obtain_dep ⟨a,ia,ak⟩ := (comp _ _).mp ik
    obtain_dep ⟨b,jb,bk⟩ := (comp _ _).mp jk
    exact mono.2 _ _ _ ia (split.1.2 _ _ _ bk ak ▸ jb)
  have dis i j k (ik : ent i k m) (jk : ent j k l) : False := by
    obtain_dep ⟨a,_,ak⟩ := (comp _ _).mp ik
    exact split.2.2.1 _ _ _ ak jk
  obtain_dep ⟨n,part⟩ := complement_bits Z im split.2.1 dis
  exact ⟨m,n,part,comp⟩

include hw py onto bs stage mono in
theoremₛ free_track (small : fin Ω) (hi : M.mem i Ω) :
    ∃ G, TrackMap_d pairs w P g D V z Φ Ψ G := by
  obtain_dep ⟨h,l,split⟩ := reserve_tracks Z hw small hi
  obtain_dep ⟨m,n,both,comp⟩ := reserve_composite Z split mono
  obtain_dep ⟨G₀,leg⟩ := single_track Z hw py enum onto bs stage split
  obtain_dep ⟨G₁,hom⟩ := single_track Z hw py enum onto bs stage both
  obtain_dep ⟨L,U,o,src,pos⟩ := bs
  have gen := stage_generated Z hw py src pos stage enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := stage
  have event U Y x y (pre : BitPull_d M w P g U Y) (ux : ent U x Ψ) (yy : ent Y y Ψ) :
      ∃ t, ent x t G₁ ∧ ent y t G₀ := by
    obtain_dep ⟨W,pull⟩ := bit_pull Z w P h Y
    obtain_dep ⟨t,_,wt⟩ := cm.1 _ (bit_clopen Z hw py split.1.1 pull (cm.2 _ _ yy).1)
    have full := bit_pull_compose Z py mono.1 split.1.1 comp pre pull
    exact ⟨t,hom.2.2.2 _ _ _ _ full ux wt,leg.2.2.2 _ _ _ _ pull yy wt⟩
  have range x t (xt : ent x t G₁) : ∃ y, ent y t G₀ := by
    obtainₛ Y,ran := ⟪ranₛ(G₀)⟫ via leg.1.function.1,leg.1.function.2.1
    obtain_dep ⟨N,closed,read⟩ := complete_preimage Z hom.1 (complete_image Z ba ba leg.1 ran)
    apply (ran t).mp
    apply (read _ _ xt).mp
    refine gen.2.2.2 N closed ?_ ?_ x (hom.1.function.input_mem_of_pairMember xt)
    · intro p u _ _ pu
      exact (read _ _ (hom.2.2.1 _ _ pu)).mpr ((ran _).mpr ⟨u,leg.2.2.1 _ _ pu⟩)
    intro U u pu
    obtain_dep ⟨W,pre⟩ := bit_pull Z w P g U
    obtain_dep ⟨y,_,wy⟩ := cm.1 _ (bit_clopen Z hw py mono.1 pre (cm.2 _ _ pu).1)
    obtain_dep ⟨v,uv,yv⟩ := event _ _ _ _ pre pu wy
    exact (read _ _ uv).mpr ((ran _).mpr ⟨y,yv⟩)
  obtain_dep ⟨G,fg,read⟩ := embedding_factor Z ba ba leg.1 leg.2.1.2 hom.1 range
  refine ⟨G,fg,⟨fg.function,?_⟩,fun p x px => (read _ _).mpr
    ⟨x,hom.2.2.1 _ _ px,leg.2.2.1 _ _ px⟩,fun _ _ _ _ pre ux yy =>
      (read _ _).mpr (event _ _ _ _ pre ux yy)⟩
  intro x y z xz yz
  obtain_dep ⟨a,xa,za⟩ := (read _ _).mp xz
  obtain_dep ⟨b,yb,zb⟩ := (read _ _).mp yz
  exact hom.2.1.2 _ _ _ xa (leg.1.function.1.2 _ _ _ zb za ▸ yb)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

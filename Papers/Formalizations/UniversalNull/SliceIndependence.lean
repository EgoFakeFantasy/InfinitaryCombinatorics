import Formalizations.UniversalNull.OmittedBits
import Formalizations.UniversalNull.FreeTracks

/-! A nonzero event on the retained bits meets every nonempty clopen constraint on the omitted bits. This uses the full random forcing in the intermediate extension. -/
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

include hw py stage mono in
theoremₛ tracks_compose (fh : fn h w w) (indices : Composite_d M g h m)
    (first : TrackMap_d pairs w P g D V z Φ Ψ G)
    (second : TrackMap_d pairs w P h D V z Φ Ψ G₀) :
    ∃ G₁, TrackMap_d pairs w P m D V z Φ Ψ G₁ ∧ Composite_d M G G₀ G₁ := by
  obtain_dep ⟨G₁,ff,comp⟩ := compose_graph Z first.1 second.1
  have hom := compose_complete Z first.1 second.1 comp ff
  refine ⟨G₁,⟨hom,⟨ff,?_⟩,fun p x px => (comp _ _).mpr
    ⟨x,first.2.2.1 _ _ px,second.2.2.1 _ _ px⟩,?_⟩,comp⟩
  · intro x y t xt yt
    obtain_dep ⟨a,xa,at'⟩ := (comp _ _).mp xt
    obtain_dep ⟨b,yb,bt⟩ := (comp _ _).mp yt
    exact first.2.1.2 _ _ _ xa (second.2.1.2 _ _ _ bt at' ▸ yb)
  intro U Y x y pre ux yy
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := stage
  obtain_dep ⟨W,pull⟩ := bit_pull Z w P g U
  obtain_dep ⟨s,_,ws⟩ := cm.1 _ (bit_clopen Z hw py mono.1 pull (cm.2 _ _ ux).1)
  obtain_dep ⟨A,step⟩ := bit_pull Z w P h W
  have full := bit_pull_compose Z py mono.1 fh indices pull step
  have eq : A = Y := Z.1.eq_of_same_members _ _ fun a => (full a).trans (pre a).symm
  exact (comp _ _).mpr ⟨s,first.2.2.2 _ _ _ _ pull ux ws,second.2.2.2 _ _ _ _ (eq ▸ step) ws yy⟩

include hw py onto bs stage part split in
theoremₛ split_independent (track : TrackMap_d pairs w P h D V z Φ Ψ G)
    (pre : BitPull_d M w P l U Y) (cl : Clopen_d M w P U) (ne : ∃ a, M.mem a U)
    (hp : M.mem p I) (px : ent p x G) (yy : ent Y y Ψ) (meet : Meet_d pairs D V x y d) : d ≠ z := by
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,stage₂⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨r,hom,bij,act⟩ :=
    random_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l hw py bs stage part stage₂ split
  have two := stage₂
  obtain_dep ⟨_,_,_,reg,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,ff,_,read⟩ := two
  obtain_dep ⟨s,_,ps⟩ := ff.2.2 _ hp
  have xs := track_in_split Z hw py enum onto bs stage part stage₂ split hom bij act track _ _ _ px ps
  obtain_dep ⟨v,_,uv⟩ := cm.1 _ cl
  have yv := act.2.2 _ _ _ _ pre uv yy
  obtain_dep ⟨_,Q,rp,qs⟩ := (read _ _).mp ps
  have nz : Q ≠ z := fun eq => reg.2.1 p (eq ▸ rp.2.1)
  intro eq
  subst d
  exact (cm.2 _ _ uv).2.2.2.1 ne Q ((reg.1 _).mpr rp.1) nz s z qs
    (meet_comm_d pairs (hom.meet _ _ _ _ _ _ xs yv hom.zero meet)) rfl

include hw py onto bs stage part mono in
theoremₛ slice_independent (small : fin Ω) (hi : M.mem i Ω) (track : TrackMap_d pairs w P g D V z Φ Ψ G)
    (slice : BitSlice_d M w P g U) (uy : ent U y Ψ) (hp : M.mem p I) (px : ent p x G)
    (meet : Meet_d pairs D V x y d) : d ≠ z := by
  obtain_dep ⟨h,l,split⟩ := reserve_tracks Z hw small hi
  obtain_dep ⟨m,n,both,comp⟩ := reserve_composite Z split mono
  obtain_dep ⟨G₀,leg⟩ := single_track Z hw py enum onto bs stage split
  obtain_dep ⟨G₁,combined,read⟩ := tracks_compose Z hw py stage mono split.1.1 comp track leg
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P h U
  obtain_dep ⟨X,cl,ne,pull⟩ := omitted_side Z hw py split comp both slice.1 slice.2.1 slice.2.2.1 pre
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := st
  obtain_dep ⟨v,_,yv⟩ := cm.1 _ (bit_clopen Z hw py split.1.1 pre slice.1)
  have edge := leg.2.2.2 _ _ _ _ pre uy yv
  obtain_dep ⟨u,_,xu⟩ := leg.1.function.2.2 _ (track.1.function.output_mem_of_pairMember px)
  have pu := (read _ _).mpr ⟨x,px,xu⟩
  intro eq
  subst d
  exact split_independent Z hw py enum onto bs stage part both combined pull cl ne hp pu yv
    (leg.1.meet _ _ _ _ _ _ xu edge leg.1.zero meet) rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

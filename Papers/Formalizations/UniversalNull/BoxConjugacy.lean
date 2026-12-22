import Formalizations.UniversalNull.SliceEqualizer
import Formalizations.UniversalNull.KeyBoxMotion
import Formalizations.UniversalNull.PackedMotion

/-! Conjugating the global action on a fixed unary box by its complete slice isomorphism yields the packed key action on every event. -/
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
variable (small : fin Ω) (subΩ : M.MemberSubset Ω w) (idx : TapeIndex_d M w Ω Ω₀)
local_alias "bit" => fun c i j => Bit_d M Ω₀ c i w j
local_alias "sum" => M.IsOrdinalAddition pairs
variable (shift : KeyShift_d pairs w Ω Ω₀ g)
variable (box : KeyCylinder_d M w P Ω Ω₀ U)
    (fix : FixesKeys_d M σ) (act : UnaryAction_d pairs w P σ τ)
    (ten : Prefix.Tensor_d pairs w P Ω Ω₀ τ α)
    (ch : Channel_d pairs w Ω₀ w i h)
variable {F₀ G₃ Y' L' U' : M.Domain} (cart : prod X w P) (fam : Family_d pairs w P X F₀)
    (base : CompressedBase_d pairs w P F₀ Y' L' z B R b G₃ Γ)
    (sg : ent σ γ Γ) (src : Cbh_d pairs D V z D V z δ) (dst : Cbh_d pairs D V z D V z β)
    (move : InputMotion_d pairs w P B Φ Ψ γ β α)
    (packed : PackedMove_d pairs w P Ω Ω₀ Φ Ψ σ γ δ)

include iso in
theoremₛ slice_acts (dst : Cbh_d pairs D V z D V z β)
    (fixed : ent s s β) (xy : ent x y β) (px : ent p x G) (qy : ent q y G) :
    ∃ a b, ent p a L ∧ ent q b L ∧ ent a b β := by
  obtain ⟨_,proj,_,graph,_,_,comp⟩ := iso
  obtain_dep ⟨a,_,xa⟩ := proj.function.2.2 _ (dst.function.input_mem_of_pairMember xy)
  have cut := ((graph _ _).mp xa).2
  obtain_dep ⟨b,_,ab⟩ := dst.function.2.2 _ cut.1
  exact ⟨a,b,(comp _ _).mpr ⟨x,px,xa⟩,(comp _ _).mpr ⟨y,qy,(graph _ _).mpr
    ⟨dst.function.output_mem_of_pairMember xy,dst.meet _ _ _ _ _ _ xy fixed ab cut⟩⟩,ab⟩

include hw py onto stage part track us iso subΩ idx shift box fix act ten ch dst move in
theoremₛ slice_test (fp : Pieces_d pairs w P X n σ) (hi : M.mem i Ω)
    (event : KeyEvent_d M P i σ X₀ X₁)
    (one : BitPull_d M w P h X₀ Y₀) (two : BitPull_d M w P h X₁ Y₁)
    (px : ent Y₀ p Ψ) (qy : ent Y₁ q Ψ) :
    ∃ a b, ent p a L ∧ ent q b L ∧ ent a b β := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := st
  obtain_dep ⟨Q,first⟩ := bit_pull Z w P g Y₀
  obtain_dep ⟨O,second⟩ := bit_pull Z w P g Y₁
  have cq := bit_clopen Z hw py shift.1.1 first (cm.2 _ _ px).1
  obtain_dep ⟨x,hx,qx⟩ := cm.1 _ cq
  obtain_dep ⟨y,hy,oy⟩ := cm.1 _ (bit_clopen Z hw py shift.1.1 second (cm.2 _ _ qy).1)
  obtain_dep ⟨r,twin⟩ := move.2.2.1
  obtain_dep ⟨N',back⟩ := pre_exists Z P r Q
  have front := twin_pre Z (swap_twin Z twin) cq.1 back
  obtain_dep ⟨v,_,nv⟩ := cm.1 _ (pre_clopen Z twin.2.1 twin.2.2.2.2 cq back)
  have same := box_transfer Z hw py subΩ idx shift box fix act ten ch fp hi
    event one two first second front ⟨r,twin⟩
  have xv := move.2.2.2 _ _ _ _ front qx nv
  have fixed := move.2.2.2 _ _ _ _ (box_pre Z hw py subΩ idx shift box fix act ten) us us
  obtain ⟨_,proj,_,graph,_,_,comp⟩ := iso
  obtain_dep ⟨a,_,xa⟩ := proj.function.2.2 _ hx
  obtain_dep ⟨b,_,yb⟩ := proj.function.2.2 _ hy
  have cut := ((graph _ _).mp xa).2
  obtain_dep ⟨d,_,ad⟩ := dst.function.2.2 _ cut.1
  have eq := clopen_mask Z hw py enum onto stage part us nv oy same
    (dst.meet _ _ _ _ _ _ xv fixed ad cut) ((graph _ _).mp yb).2
  exact ⟨a,b,(comp _ _).mpr ⟨x,track.2.2.2 _ _ _ _ first px qx,xa⟩,
    (comp _ _).mpr ⟨y,track.2.2.2 _ _ _ _ second qy oy,yb⟩,eq ▸ ad⟩


include hw py onto stage part track us iso subΩ idx shift box fix act ten cart fam base sg src dst move packed in
theoremₛ box_conjugacy (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ) :
    Equivariant_d M L δ β := by
  have fixed := move.2.2.2 _ _ _ _ (box_pre Z hw py subΩ idx shift box fix act ten) us us
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,ff,_⟩ := st
  refine slice_intertwine Z track iso gen src dst fixed ?_ ?_
  · intro p x px
    obtain_dep ⟨q,hq,pq⟩ := positive_label Z base sg (ff.input_mem_of_pairMember px)
    obtain_dep ⟨y,_,qy⟩ := ff.2.2 _ hq
    obtain_dep ⟨a,b,out⟩ := slice_acts Z iso dst fixed (move.2.1 _ _ _ _ pq px qy)
      (track.2.2.1 _ _ px) (track.2.2.1 _ _ qy)
    exact ⟨y,a,b,packed.1 _ _ _ _ pq px qy,out⟩
  intro i hi h ch X₀ Y₀ p cx one px
  have hs := base.2.2.1.1.input_mem_of_pairMember sg
  obtain_dep ⟨n,_,fp⟩ := (fam _).mp hs
  obtainₛ H',cut := ⟪t ∈ F₀ | fixesKeys_sat_l(t)⟫
  have sub : M.MemberSubset H' F₀ := fun _ ht => ((cut _).mp ht).1
  obtain_dep ⟨X₁,cy,event⟩ := push_key_clopen Z hw py cart fam sub
    (fun _ ht => ((cut _).mp ht).2) (subΩ _ hi) ((cut _).mpr ⟨hs,fix⟩) cx
  obtain_dep ⟨Y₁,two⟩ := bit_pull Z w P h X₁
  obtain_dep ⟨q,_,qy⟩ := cm.1 _ (bit_clopen Z hw py ch.1.1 two cy)
  obtain_dep ⟨a,b,out⟩ := slice_test Z hw py enum onto stage part track us iso subΩ idx shift box fix act ten ch dst move
      fp hi event one two px qy
  exact ⟨q,a,b,packed.2 _ hi _ ch _ _ _ _ _ _ cx cy event one two px qy,out⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

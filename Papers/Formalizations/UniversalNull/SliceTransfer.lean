import Formalizations.UniversalNull.SliceMap
import Formalizations.UniversalNull.BlockRectangle

/-! The slice isomorphism carries early ranges into the same early ranges and preserves rectangles with the original second factor. -/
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

include iso in
theoremₛ slice_positive (part : PositivePart_d M D V z I J) (xy : ent x y L) :
    M.mem x I ↔ M.mem y I := by
  obtain ⟨_,_,cut,_,hom,bij,_⟩ := iso
  have h := hom.function
  rw [part.1,part.1]
  exact ⟨fun a => ⟨((cut _).mp (h.output_mem_of_pairMember xy)).1,fun e =>
    a.2 (bij.1.2 _ _ _ (e ▸ xy) hom.zero)⟩,
    fun b => ⟨h.input_mem_of_pairMember xy,fun e => b.2 (h.1.2 _ _ _ (e ▸ xy) hom.zero)⟩⟩

include iso ba in
theoremₛ slice_order (xy : ent x y L) (uv : ent u v L) : ent x u V ↔ ent y v V :=
  embedding_le Z ba iso.1 iso.2.2.2.2.1 iso.2.2.2.2.2.1.1.2 xy uv

include iso hw py stage mono track us in
theoremₛ slice_lift (xy : ent x y L) (mem : InLift_d pairs D V z Φ Ψ Δ x) :
    InLift_d pairs D V z Φ Ψ Δ y := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := stage
  obtain_dep ⟨a,xa,ay⟩ := (iso.2.2.2.2.2.2 _ _).mp xy
  intro Q closed cols test
  obtain_dep ⟨N',pre,read⟩ := complete_preimage Z track.1 closed
  refine closed.2.2.1 a ((read _ _ xa).mp (mem N' pre ?_ ?_)) s (test _ _ us)
    y ((iso.2.2.2.1 _ _).mp ay).2
  · intro i p v ip pv
    exact (read _ _ (track.2.2.1 _ _ pv)).mpr (cols _ _ _ ip pv)
  intro X v xv
  obtain_dep ⟨Y,pull⟩ := bit_pull Z w P g X
  obtain_dep ⟨t,_,yt⟩ := cm.1 _ (bit_clopen Z hw py mono.1 pull (cm.2 _ _ xv).1)
  exact (read _ _ (track.2.2.2 _ _ _ _ pull xv yt)).mpr (test _ _ yt)


include iso track in
theoremₛ slice_column_meet (xy : ent x y L) (de : ent d e L) (pv : ent p v Φ)
    (cut : Meet_d pairs D V x v d) : Meet_d pairs D V y v e := by
  obtain ⟨_,_,_,proj,_,_,comp⟩ := iso
  obtain_dep ⟨a,xa,ay⟩ := (comp _ _).mp xy
  obtain_dep ⟨b,db,be⟩ := (comp _ _).mp de
  have right := ((proj _ _).mp be).2
  have left := ((proj _ _).mp ay).2
  have both := track.1.meet _ _ _ _ _ _ xa (track.2.2.1 _ _ pv) db cut
  refine ⟨right.1,?_⟩
  intro r hr
  rw [right.2 _ hr,both.2 _ hr,left.2 _ hr]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

include iso ba hw py stage part mono track us in
theoremₛ slice_rectangle (pq : ent p q L) (rect : LiftRectangle_d pairs D V z I Φ Ψ Δ Θ p) :
    LiftRectangle_d pairs D V z I Φ Ψ Δ Θ q := by
  obtain_dep ⟨x,i,b',v,d,hx,mem,ib,bv,hv,meet,nz,dp⟩ := rect
  have ff := iso.2.2.2.2.1.function
  obtain_dep ⟨y,_,xy⟩ := ff.2.2 _ ((part.1 _).mp hx).1
  obtain_dep ⟨e,_,de⟩ := ff.2.2 _ meet.1
  have he := (slice_positive Z iso part de).mp ((part.1 _).mpr ⟨meet.1,nz⟩)
  exact ⟨y,i,b',v,e,(slice_positive Z iso part xy).mp hx,
    slice_lift Z hw py stage mono track us iso xy mem,ib,bv,hv,
    slice_column_meet Z track iso xy de bv meet,((part.1 _).mp he).2,
    (slice_order Z iso ba de pq).mp dp⟩

include iso ba hw py stage part mono track us in
theoremₛ slice_earlier (pq : ent p q L) (hp : M.mem x I) (xp : ent x p V)
    (mem : InLift_d pairs D V z Φ Ψ Δ x) :
    ∃ y, M.mem y I ∧ ent y q V ∧ InLift_d pairs D V z Φ Ψ Δ y := by
  obtain_dep ⟨y,_,xy⟩ := iso.2.2.2.2.1.function.2.2 _ ((part.1 _).mp hp).1
  exact ⟨y,(slice_positive Z iso part xy).mp hp,(slice_order Z iso ba xy pq).mp xp,
    slice_lift Z hw py stage mono track us iso xy mem⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

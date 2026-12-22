import Formalizations.UniversalNull.GridBound
import Formalizations.UniversalNull.PrefixSampledForest

/-! A positive late sample box under the simultaneous bound cannot see a majority at any target cylinder. -/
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
open Prefix
variable {Φ Ψ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
open Birth
variable (part : PositivePart_d M D V z I J)
variable {α₁ δ : M.Domain}
variable {α₂ β₂ ψ γ₀ D₂ V₂ H₂ : M.Domain}
    (grid : Bits_d M w L O o e) (small : fin L)
    (hN : M.mem N w) (lay : Layout_d M P a₀ N L)
    (random : Full_d pairs w P D₂ V₂) (lk : ClopenLink_d pairs w P D₂ Ψ H₂)

include hw py in
theoremₛ payload_below (ch : Channel_d pairs w O e u h) (hu : M.mem u L)
    (tile : Tile_d M u v i a) (uy : ent u y Q) (hm : M.mem m w)
    (ev : Prefix.Event_d M P L O o e m Q Y) (cyl : Tube_d M P m y U)
    (pull : BitPull_d M w P h U W₀) : M.MemberSubset Y W₀ := by
  intro x hx
  obtain ⟨xp,test⟩ := (ev x).mp hx
  obtain_dep ⟨t',read⟩ := bit_read Z ch.1.1 x
  refine (pull _).mpr ⟨xp,t',(cyl _).mpr ⟨(py _).mpr read.1,?_⟩,read⟩
  intro j hj
  obtain_dep ⟨k',_,jk⟩ := ch.1.1.2.2 _ ((hw.isOrdinal kp).transitive m hm j hj)
  exact ((test _ hu _ _ _ _ tile uy).2.2 _ hj _ ((ch.2 _ _).mp jk).2).trans (read.2 _ _ jk)

include hw py onto stage part grid small hN lay random lk in
theoremₛ quiet_box (quiet : GridBound_d pairs w P B R b X D V z Φ Ψ I L O e n d)
    (hm : M.mem m w) (nm : M.MemberSubset n m) (fq : fn Q L P)
    (box : BoxVal_d pairs w P D₂ L O o e m Q U) (uv : ent U v H₂)
    (hr : M.mem r I) (rd : ent r d V) (rv : ent r v V)
    (hu : M.mem u L) (uy : ent u y Q) (cyl : Tube_d M P m y Y)
    (maj : MajorityWitness_d M B R b w X Y p) (pi : ent p i Φ) :
    ¬ ent r i V := by
  obtain_dep ⟨h,G,ch,track,tail⟩ := quiet _ hu
  obtain_dep ⟨a,_,b',_,t',tile,_⟩ := lay.1 _ hu
  obtain_dep ⟨W',ev,rep⟩ := box
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := st
  have value := (read_link Z hw py random map lk (event_clopen Z hw small grid hN lay hm ev) rep).mp uv
  obtain_dep ⟨T',pull⟩ := bit_pull Z w P h Y
  have sub := payload_below Z hw py ch hu tile uy hm ev cyl pull
  have cy := clopen_tube hm cyl
  obtain_dep ⟨j,_,yj⟩ := map.1 _ cy
  obtain_dep ⟨l,hl,tl⟩ := map.1 _ (bit_clopen Z hw py ch.1.1 pull cy)
  have hv := (map.2 _ _ value).2.1
  have le := reflect_order Z ba part enum onto hv hl fun _ gen =>
    (reads_clopens Z hw py stage enum onto part gen).2.2 _ _ _ _ value tl sub
  intro ri
  exact tail _ hm nm _ (fq.output_mem_of_pairMember uy) _ _ _ _ _ cyl maj pi yj
    (track.2.2.2 _ _ _ _ pull yj tl) _ hr rd ri
    (ba.order.trans _ _ _ ((part.1 _).mp hr).1 hv hl rv le)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

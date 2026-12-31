import Formalizations.UniversalNull.TrackMap
import Formalizations.UniversalNull.RandomFubini

/-! Existence, intrinsic uniqueness and first-coordinate reading of a track embedding. -/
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
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)

include hw py onto stage part in
theoremₛ random_after_stage :
    ∃ K₂ H₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂,
    RandomStage_d pairs w P I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,hc,_,_,_,_,reg,ba,_⟩ := stage
  have ord := part_order Z ba (fun _ h => h) part
  obtain_dep ⟨_,hC,up⟩ := positive_opens Z hc reg ba part.1
  obtain_dep ⟨K₂,H₂,z',fam,bot,rel,base⟩ := ropen_completion_l zf ord
  have eq := Z.1.eq_of_same_members z' z fun x => iff_of_false (bot x) (reg.2.1 x)
  subst z'
  have ro : Forest.Regular_d M I J K₂ H₂ z := ⟨fam,bot,rel⟩
  exact ⟨K₂,H₂,random_stage Z hw py ord hC
    (fun _ hi => (part.2 _ _).mpr ⟨hi,hC,up _ hi⟩) ro base enum onto⟩

include hw py onto bs stage in
theoremₛ track_unique (ff : fn h w w)
    (first : TrackMap_d pairs w P h D V z Φ Ψ G)
    (second : TrackMap_d pairs w P h D V z Φ Ψ g) : G = g := by
  obtain_dep ⟨L,U,a,src,pos⟩ := bs
  have gen := stage_generated Z hw py src pos stage enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := stage
  apply rigid_input Z gen ba first.1 second.1
  · intro p i pi y iy
    exact first.1.function.1.2 _ _ _ (first.2.2.1 _ _ pi) iy ▸ second.2.2.1 _ _ pi
  intro U i ui y iy
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P h U
  obtain_dep ⟨j,_,yj⟩ := map.1 _ (bit_clopen Z hw py ff pre (map.2 _ _ ui).1)
  exact first.1.function.1.2 _ _ _ (first.2.2.2 _ _ _ _ pre ui yj) iy ▸
    second.2.2.2 _ _ _ _ pre ui yj

include hw py onto bs stage part stage₂ split in
theoremₛ track_in_split (hom : Cbh_d pairs D V z D₂ V₂ z₂ r)
    (bij : M.IsSetBijectionFromTo pairs r D D₂) (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r)
    (track : TrackMap_d pairs w P h D V z Φ Ψ G) :
    ∀ i j s, ent i j G → ent i s Φ₂ → ent j s r := by
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := two
  obtain_dep ⟨δ,col,dh,_⟩ := trivial_input Z hw py enum onto ba part stage₂
  obtain_dep ⟨g,other,comp⟩ := packed_track Z hw py enum onto stage part stage₂ hom bij act col dh
  have eq := track_unique Z hw py enum onto bs stage split.1.1 other track
  subst g
  intro i j s ij is'
  obtain_dep ⟨x,_,ix⟩ := dh.function.2.2 _ (track.1.function.input_mem_of_pairMember ij)
  have ix' := principal_input_column Z ba part stage₂ col (ff.input_mem_of_pairMember is') ix
  obtain_dep ⟨a,ia,ax⟩ := (comp _ _).mp ix
  exact ff.1.2 _ _ _ ix' is' ▸ track.1.function.1.2 _ _ _ ia ij ▸ ax

include hw py onto bs stage split in
theoremₛ single_track : ∃ G, TrackMap_d pairs w P h D V z Φ Ψ G := by
  obtain_dep ⟨I,J,part⟩ := positive_part Z D V z
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,stage₂⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨r,hom,bij,act⟩ :=
    random_fubini Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l hw py bs stage part stage₂ split
  have one := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := one
  obtain_dep ⟨δ,col,dh,_⟩ := trivial_input Z hw py enum onto ba part stage₂
  obtain_dep ⟨G,track,_⟩ := packed_track Z hw py enum onto stage part stage₂ hom bij act col dh
  exact ⟨G,track⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

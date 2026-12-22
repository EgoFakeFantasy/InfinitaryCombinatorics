import Formalizations.UniversalNull.TrackSquare
import Formalizations.UniversalNull.CoordinateAvoid

/-! After isolating one track all remaining tracks factor through the vertical full random algebra. -/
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
variable (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z₂ Φ₂ Ψ₂ Φ g)
    (hom : Cbh_d pairs D V z D₂ V₂ z₂ r)
    (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r)

include py in
theoremₛ bit_pull_compose (fk : fn k w w) (fl : fn l w w)
    (comp : Composite_d M k l m) (pre : BitPull_d M w P k U X)
    (pull : BitPull_d M w P l X Y) : BitPull_d M w P m U Y := by
  have chain {x y u} (a : BitRead_d M w l x y) (b : BitRead_d M w k y u) :
      BitRead_d M w m x u := by
    refine ⟨b.1,?_⟩
    intro i j ij
    obtain_dep ⟨p,ip,pj⟩ := (comp i j).mp ij
    exact (a.2 _ _ pj).trans (b.2 _ _ ip)
  intro x
  rw [pull]
  refine and_congr_right fun hx => ⟨?_,?_⟩
  · rintro ⟨y,hy,xy⟩
    obtain_dep ⟨_,u,hu,yu⟩ := (pre _).mp hy
    exact ⟨u,hu,chain xy yu⟩
  rintro ⟨u,hu,xu⟩
  obtain_dep ⟨y,xy⟩ := bit_read Z fl x
  refine ⟨y,(pre _).mpr ⟨(py _).mpr xy.1,u,hu,xu.1,?_⟩,xy⟩
  intro i j ij
  obtain_dep ⟨p,_,jp⟩ := fl.2.2 _ (fk.output_mem_of_pairMember ij)
  exact (xy.2 j p jp).symm.trans (xu.2 _ _ ((comp i p).mpr ⟨j,ij,jp⟩))

include stage path act in
theoremₛ vertical_column (px : ent p x Φ) :
    ∃ y, ent x y r ∧ ent x y g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_⟩ := stage
  obtain_dep ⟨v,y,pv,vy,xy⟩ := path.2.1 _ _ px
  exact ⟨y,act.1 _ _ _ px (ff.1.2 _ _ _ pv px ▸ vy),xy⟩

include hw py onto bs stage stage₂ split path hom act in
theoremₛ vertical_track (other : TrackMap_d pairs w P m D V z Φ Ψ G)
    (inner : BitSplit_d pairs w k₀ a) (comp : Composite_d M k₀ l m) (xi : ent x i G) :
    ImageThrough_d M r g i := by
  obtain_dep ⟨n,track⟩ := single_track Z hw py enum onto bs stage inner
  obtain_dep ⟨L,U,d,src,pos⟩ := bs
  have gen := stage_generated Z hw py src pos stage enum onto
  have one := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dst,_⟩ := stage₂
  obtain_dep ⟨v,_,xv⟩ := track.1.function.2.2 _ (other.1.function.input_mem_of_pairMember xi)
  obtain_dep ⟨y,_,iy⟩ := hom.function.2.2 _ (other.1.function.output_mem_of_pairMember xi)
  refine ⟨y,v,iy,generator_square Z gen dst other.1 hom track.1 path.1 ?_ ?_ _ _ _ _ xi xv iy⟩
  · intro p u pu
    obtain_dep ⟨s,rs,gs⟩ := vertical_column Z stage path act pu
    exact ⟨u,u,s,other.2.2.1 _ _ pu,track.2.2.1 _ _ pu,rs,gs⟩
  intro A u au
  obtain_dep ⟨X,pre⟩ := bit_pull Z w P k₀ A
  obtain_dep ⟨Y,pull⟩ := bit_pull Z w P l X
  have cx := bit_clopen Z hw py inner.1.1 pre (map.2 _ _ au).1
  obtain_dep ⟨t,_,xt⟩ := map.1 _ cx
  obtain_dep ⟨j,_,yj⟩ := map.1 _ (bit_clopen Z hw py split.2.1.1 pull cx)
  obtain_dep ⟨s,xs,ts⟩ := path.2.2 _ _ xt
  have full := bit_pull_compose Z py inner.1.1 split.2.1.1 comp pre pull
  exact ⟨j,t,s,other.2.2.2 _ _ _ _ full au yj,track.2.2.2 _ _ _ _ pre au xt,
    act.2.2 _ _ _ _ pull xs yj,ts⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

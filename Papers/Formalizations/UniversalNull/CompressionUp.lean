import Formalizations.UniversalNull.MovedLeg
import Formalizations.UniversalNull.ForestColumns
import Formalizations.UniversalNull.LocalCompression

/-! Lift a simultaneous compression through an equivariant leg, allowing a fixed second factor. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ G₀ F₀ k₀ D₀ V₀ Φ₀ Ψ₀ I₀ J₀ Δ₄ : M.Domain}
    (bs₀ : BooleanStage_d pairs B₀ R₀)
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ z A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ D₀ V₀ F₀ G₀ k₀ Ψ₀ Φ₀)
    (pos : PositivePart_d M D₀ V₀ z I₀ J₀)
    (path : InputPath_d pairs D₀ V₀ z Φ₀ Ψ₀ D V z Φ Ψ Δ g)
    (leg : ProjectSection_d pairs I J I₀ J₀ q Δ₄)
    (res : ∀ i j, ent i j Δ₄ → ent i j g)
variable (grid : Prefix.Bits_d M w L O o e)
variable {α₁ : M.Domain}
open Prefix
variable {Γ Γ₁ π i₁ j₁ k₁ u₂ v₂ : M.Domain}
variable (back : ∀ s i x y, ent s i π → ent i x Φ₀ → ent s y Φ → ent y x q)
variable {Γ₀ x₁ y₁ v₁ : M.Domain}
variable {ι : M.Domain}

include part in
theoremₛ below_columns (sec : ProjectSection_d pairs I J B R ι Φ)
    (hr : M.mem r I) (xv : ent x v Φ) (yu : ent y u Φ) (pi : ent p i Φ)
    (rv : ent r v V) (ru : ent r u V)
    (combine : ∀ d, M.mem d B → ent d x R → ent d y R → ent d p R) : ent r i V := by
  obtain_dep ⟨d,hd,rd⟩ := sec.1.1.2.2 _ hr
  have read j z (jz : ent j z Φ) (rz : ent r z V) :=
    (sec.2.2.2 _ _ _ _ rd jz).mp ((part.2 _ _).mpr ⟨hr,sec.2.1.output_mem_of_pairMember jz,rz⟩)
  exact ((part.2 _ _).mp ((sec.2.2.2 _ _ _ _ rd pi).mpr
    (combine d hd (read _ _ xv rv) (read _ _ yu ru)))).2.2

include hw bs stage part bs₀ old pos path leg res back in
theoremₛ compression_up (ps : ProjectSection_d pairs B R B₀ R₀ π Δ)
    (under : UnderLeg_d M B R B₀ R₀ π Δ r q₀ q₁ s i)
    (along : AlongLeg_d M B R b B₀ R₀ b₀ Δ Γ₀ Γ₁ s)
    (hr : M.mem r B) (hi : M.mem i₁ w) (cu : Clopen_d M w P U)
    (source : CompressAt_d pairs w P D₀ V₀ Φ₀ Ψ₀ I₀ Γ₀ q₀ i₁ U d) :
    CompressAt_d pairs w P D V Φ Ψ I Γ₁ r i₁ U d := by
  obtain_dep ⟨m,hm,L,O,o,e,Γ,small,lay,grid,kept,restricted,u,hu,hits⟩ := source
  have st := stage
  have early := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  obtain_dep ⟨ord₀,_⟩ := early
  have below σ γ p (sg : ent σ γ Γ) (qp : ent q₀ p γ) : ent p i R₀ := by
    obtain_dep ⟨τ,α,β,_,src,dst,eq,stay⟩ := along _ _ (restricted _ _ sg).1
    exact moved_below Z ps under ord₀ src dst eq stay qp
  have si := under.2.2.1
  obtain_dep ⟨x,v,t',ux,sv,mt,nz⟩ := compatible_hits Z hw bs stage part bs₀ old pos leg back
    hits hu (ps.1.1.input_mem_of_pairMember si) si (ps.1.1.output_mem_of_pairMember si) below
  obtain_dep ⟨a,_,dec⟩ := cu.2
  obtain_dep ⟨Y,_,key⟩ := select_clopen Z hi cu dec
  obtain_dep ⟨Γ',cut⟩ := local_graph Z w P Y Γ₁
  obtain_dep ⟨ι,sec⟩ := stage_columns_section Z stage bs part
  refine ⟨m,hm,L,O,o,e,Γ',small,lay,grid,kept,?_,t',(part.1 _).mpr ⟨mt.1,nz⟩,?_⟩
  · intro σ τ st
    obtain ⟨edge,idle⟩ := (cut _ _).mp st
    exact ⟨edge,fun k hk z hz miss => idle k hk z hz fun h => miss ((key _ _).mp h)⟩
  intro n hn d' hd dt
  have mem a (ha : M.mem a I) := ((part.1 _).mp ha).1
  obtain ⟨dx,dv⟩ := (mt.2 _ (mem _ hd)).mp dt
  obtain_dep ⟨l,hl,ld,n',hn',nn,Q,σ,γ,q',j',y,U',v',fq,send,sg,qq,qj,jy,ly,ev,uv,lv⟩ :=
    hit_above Z stage part old pos path leg res hits ux hd dx hn
  obtain ⟨sg',supp⟩ := restricted _ _ sg
  obtain_dep ⟨τ,a',edge,ra,ha,combine⟩ := moved_leg under along hr sg' qq qj
  obtain_dep ⟨b',_,ab⟩ := sec.2.1.2.2 _ ha
  have st := (cut _ _).mpr ⟨edge,fun k hk x hx miss =>
    supp k hk x hx fun h => miss ((key _ _).mpr h)⟩
  have low := ba.order.trans l d' v (mem _ hl) (mem _ hd)
    (mem _ (sec.2.1.output_mem_of_pairMember sv)) ld dv
  exact ⟨l,hl,ld,n',hn',nn,Q,σ,τ,a',b',U',v',fq,send,st,ra,ab,
    below_columns Z part sec hl jy sv ab ly low combine,ev,uv,lv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.SideGuide
import Formalizations.UniversalNull.ForcedChargeOrder

/-! An old positive value and a demand from the new coordinate have compatible projections. Extend the state over the two commuting pairs of projections. -/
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
variable {Φ Ψ Λ Θ u₂ J₀ : M.Domain}
variable (left : Projection_d pairs C S P W f) (side : Projection_d pairs Q N P W k)
    (pa : Projection_d pairs E F C S α) (pb : Projection_d pairs E F Q N β)
    (sa : Section_d pairs E F C S α Φ) (sb : Section_d pairs E F Q N β G)
    (alg : BooleanZF.Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (big : BooleanZF.Cba_d pairs B H o) (pos : PositivePart_d M B H o E F)
    (inc : Inclusion_d pairs A R z B H o h)
    (onpos : ∀ x y, M.mem x C → ent x y h → ent x y Φ)
variable (op : Cond_order_d M P W P) (od : Cond_order_d M D V D)
    (ox : Cond_order_d M X T X) (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (hc : M.mem c X) (high : ∀ p, M.mem p X → ent p c T)
    (sec : Section_d pairs C S P W f I)
    (right : Projection_d pairs D V P W g) (sct : Section_d pairs D V P W g K)
    (pj : Projection_d pairs X T D V j) (sj : Section_d pairs X T D V j L)
    (pl : Projection_d pairs X T Q N l)
    (low : Tiles_d M P W S N f k α β) (up : Tiles_d M P W V N g k j l)
    (nt : NamedCharge_d M w D V b A R z t) (truth : TruthOn_d M D V b I K t)
    (tv : Nmap_d M L t v) (enum : Nat → M.Domain) (onto : Function.Surjective enum)

include hw left side pa sa sb alg part big pos inc onpos op od ox hb top hc high sec right sct
    pj sj pl low up nt truth tv onto in
theoremₛ crosses_side (read : SideGuide_d M l G J) :
    Crosses_d pairs X T c B H o v h J := by
  rintro x y xy p hp hit d q dq ⟨r,hr,rq⟩ a m
  obtain_dep ⟨u,qu,ud⟩ := (read _ _).mp dq
  obtain_dep ⟨s,hs,rs⟩ := pj.1.2.2 _ hr.1
  obtain_dep ⟨t',_,rt⟩ := pl.1.2.2 _ hr.1
  have nv := mapped_state Z hw od ox pj hb top sj hc high nt tv enum onto
  have old := (projection_hit Z hw od ox pj hb top sj hc high nt tv enum onto rs).mp
    (charge_below Z ox hc high nv enum onto hp hr.1 hr.2.2 hit)
  have hx := (part.1 _).mpr ⟨inc.1.1.input_mem_of_pairMember xy,
    hit_nonzero Z od hb top nt enum onto hs old⟩
  obtain_dep ⟨i,j',xi,sj',ji⟩ := state_upper Z hw od hb top left alg part sec right sct nt
    enum onto op truth _ hx _ hs old
  obtain_dep ⟨k',sk,tk⟩ := up.1 _ _ _ rs rt
  obtain_dep ⟨b',_,ub⟩ := side.1.2.2 _ (pl.1.output_mem_of_pairMember qu)
  have eq := right.1.1.2 _ _ _ sk sj'
  subst k'
  have tu := pl.2.2.1 _ _ _ _ rt qu rq
  exact tile_nonzero Z pa sa sb big pos low xi ub (right.1.output_mem_of_pairMember sj') ji
    (side.2.2.1 _ _ _ _ tk ub tu) (onpos _ _ hx xy) ud m

include hw left side pa sa sb alg part big pos inc onpos op od ox hb top hc high sec right sct
    pj sj pl low up nt truth onto in
theoremₛ common_charge :
    ∃ v u J, Nmap_d M L t v ∧ NamedCharge_d M w X T c B H o u ∧ NamedAgreement_d M X T c v h u ∧
      SideGuide_d M l G J ∧ Guide_d M X T B H o J ∧ NamedCarry_d pairs X T c B H J u := by
  obtain_dep ⟨J,read,guide⟩ := side_guide Z sb pos pl
  obtain_dep ⟨v,tv⟩ := nmap_exists_l M zf L t
  have nv := mapped_state Z hw od ox pj hb top sj hc high nt tv enum onto
  have cross := crosses_side Z hw left side pa sa sb alg part big pos inc onpos op od ox hb top
    hc high sec right sct pj sj pl low up nt truth tv enum onto read
  obtain_dep ⟨u,nu,ag,keep⟩ := choose_guided Z hw ox hc high alg big inc nv enum onto guide cross
  exact ⟨v,u,J,tv,nu,ag,read,guide,force_carry Z ox hc high enum onto guide nu keep⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

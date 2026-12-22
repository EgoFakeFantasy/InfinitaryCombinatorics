import Formalizations.UniversalNull.DenseTruth

/-! A charged event has charged projection, so it is compatible with each old fixed event required by the projected condition. -/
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
variable (nu : NamedCharge_d M w X T c B H o u)
    (agree : NamedAgreement_d M X T c v h u) (read : SideGuide_d M l G J)
    (guide : Guide_d M X T B H o J) (carry : NamedCarry_d pairs X T c B H J u)
    (oq : Cond_order_d M Q N Q)

include hw pa sa alg part big pos inc onpos od ox hb top hc high pj sj nt tv onto nu agree in
theoremₛ charged_projection (ps : ent p s j) (ax : ent a x α)
    (hit : ChargeAt_d M X T c u a p) : ChargeAt_d M D V b t x s := by
  have hp := pj.1.input_mem_of_pairMember ps
  have hx := pa.1.output_mem_of_pairMember ax
  obtain_dep ⟨y,hy,xy⟩ := inc.1.1.2.2 _ ((part.1 _).mp hx).1
  have ay := (sa.2.2 _ _ _ _ ax (onpos _ _ hx xy)).mpr
    ((part_order Z alg (fun _ h => h) part).refl _ hx)
  have at_y := charge_at_mono Z hw ox hc high big nu enum onto hp hy ((pos.2 _ _).mp ay).2.2 hit
  have nv := mapped_state Z hw od ox pj hb top sj hc high nt tv enum onto
  exact (projection_hit Z hw od ox pj hb top sj hc high nt tv enum onto ps).mp
    ((agreement_at Z hw ox hc high inc nv enum onto nu agree hp xy).mpr at_y)

include hw left pa sa alg part big pos inc onpos op od ox hb top hc high sec right sct pj sj
    nt truth tv onto nu agree in
theoremₛ charged_compatible (ps : ent p s j) (ha : M.mem a E)
    (hit : ChargeAt_d M X T c u a p) (ix : ent i x I) (it : ent i d K)
    (sd : ent s d V) (xy : ent x y Φ) :
    Cmp_d M E F E a y := by
  obtain_dep ⟨v',hv,av⟩ := pa.1.2.2 _ ha
  have old := charged_projection Z hw pa sa alg part big pos inc onpos od ox hb top hc high pj sj nt
    tv enum onto nu agree ps av hit
  obtain_dep ⟨r,l,vr,sl,lr⟩ := state_upper Z hw od hb top left alg part sec right sct nt enum onto op
    truth _ hv _ (pj.1.output_mem_of_pairMember ps) old
  obtain_dep ⟨v₀,hv₀,vv,vl⟩ := left.2.2.2 _ _ vr _ (right.1.output_mem_of_pairMember sl) lr
  have vx := (sec.2.2 _ _ _ _ vl ix).mpr ((sct.2.2 _ _ _ _ sl it).mp sd)
  obtain_dep ⟨e,he,ea,ev⟩ := pa.2.2.2 _ _ av _ hv₀ vv
  exact ⟨e,⟨he,proper Z he,ea⟩,(sa.2.2 _ _ _ _ ev xy).mpr vx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

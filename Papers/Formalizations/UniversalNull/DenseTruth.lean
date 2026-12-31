import Formalizations.UniversalNull.TiledProduct
import Formalizations.UniversalNull.ForcedChargeOrder

/-! A dense set of tests suffices for truth on an entire common algebra. A gap in the order would contain a test disjoint from the charged event. -/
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
variable {R₂ z₂ : M.Domain}
    (fixed : BooleanZF.Cba_d pairs A₂ R₂ z₂) (fixpos : PositivePart_d M A₂ R₂ z₂ Y O)
    (src : Projection_d pairs E F Y O μ) (srcSec : Section_d pairs E F Y O μ σ)
    (dst : Projection_d pairs X T Y O ν) (dstSec : Section_d pairs X T Y O ν τ)

include fixed fixpos src srcSec dst dstSec ox hc high onto nu in
theoremₛ dense_truth
    (dense : ∀ r, M.mem r Y → ∃ i, M.mem i Y ∧ ent i r O ∧
      ∀ p, ent p i ν → ∀ a, M.mem a E → ChargeAt_d M X T c u a p →
        ∀ d, ent i d σ → Cmp_d M E F E a d) :
    TruthOn_d M X T c σ τ u := by
  intro j a y ja jy p hp hit
  have hj := srcSec.1.input_mem_of_pairMember ja
  have ha := srcSec.1.output_mem_of_pairMember ja
  obtain_dep ⟨t,ht,pt⟩ := dst.1.2.2 _ hp
  have hj' := ((fixpos.1 _).mp hj).1
  have ht' := ((fixpos.1 _).mp ht).1
  apply (dstSec.2.2 _ _ _ _ pt jy).mpr
  refine (fixpos.2 _ _).mpr ⟨ht,hj,?_⟩
  obtain_dep ⟨n,neg⟩ := fixed.imp j z₂ hj' fixed.bot_mem
  obtain_dep ⟨r,m⟩ := fixed.meet t n ht' neg.1
  apply (fixed.toBoolean_d.neg_test_l pairs ht' hj' neg m).mpr
  apply Classical.byContradiction
  intro nz
  have hr := (fixpos.1 _).mpr ⟨m.1,nz⟩
  obtain ⟨rt,rn⟩ := BooleanZF.meet_bounds_d pairs fixed.order m
  obtain_dep ⟨i,hi,ir,live⟩ := dense r hr
  have oy := part_order Z fixed (fun _ h => h) fixpos
  have it := oy.trans _ _ _ hi hr ht ir ((fixpos.2 _ _).mpr ⟨hr,ht,rt⟩)
  obtain_dep ⟨q,hq,qp,qi⟩ := dst.2.2.2 _ _ pt _ hi it
  obtain_dep ⟨d,_,id⟩ := srcSec.1.2.2 _ hi
  obtain_dep ⟨e,ea,ed⟩ := live _ qi a ha (charge_below Z ox hc high nu enum onto hp hq qp hit) _ id
  obtain_dep ⟨s,hs,es⟩ := src.1.2.2 _ ea.1
  have sj := (srcSec.2.2 _ _ _ _ es ja).mp ea.2.2
  have si := (srcSec.2.2 _ _ _ _ es id).mp ed
  have sr := oy.trans _ _ _ hs hi hr si ir
  obtain ⟨s₀,sn⟩ := (fixpos.1 _).mp hs
  exact sn (fixed.toBoolean_d.disjoint_l pairs hj' s₀ neg ((fixpos.2 _ _).mp sj).2.2
    (fixed.order.trans _ _ _ s₀ m.1 neg.1 ((fixpos.2 _ _).mp sr).2.2 rn))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

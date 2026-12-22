import Formalizations.UniversalNull.ChargedProjection
import Formalizations.UniversalNull.CompleteProjection

/-! Pass to a positive charged subevent below the required side coordinate before projecting to the old algebra. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DenseMeets_d / denseMeets_m (B H E F Φ G) in M using I₀ :=
  ⟪∀ a ∈ E, ∃ x q y d m, entry_sat_l(x,y,Φ) ∧ entry_sat_l(q,d,G) ∧
    BooleanZF.meet_sat_d(B,H,y,d,m) ∧ m ∈ E ∧ entry_sat_l(m,a,F)⟫

include left pa sa sb big pos onpos op low in
theoremₛ dense_meets (dense : DenseTiles_d pairs B H E f k h G) : DenseMeets_d pairs B H E F Φ G := by
  intro a ha
  obtain_dep ⟨x,q,i,y,d,m,xi,qi,xy,qd,meet,ma⟩ := dense _ ha
  have hi := left.1.output_mem_of_pairMember xi
  have xy' := onpos _ _ (left.1.input_mem_of_pairMember xi) xy
  have nz := tile_nonzero Z pa sa sb big pos low xi qi hi (op.refl _ hi) (op.refl _ hi) xy' qd meet
  have hm := (pos.1 _).mpr ⟨meet.1,nz⟩
  exact ⟨x,q,y,d,m,xy',qd,meet,hm,(pos.2 _ _).mpr ⟨hm,ha,ma⟩⟩

include big pos sb pl ox hc high nu onto guide carry read in
theoremₛ cut_to_side (pr : ent p r l) (rq : ent r q N) (qd : ent q d G)
    (ha : M.mem a E) (hit : ChargeAt_d M X T c u a p) :
    ∃ e, M.mem e E ∧ ent e a F ∧ ent e d F ∧ ChargeAt_d M X T c u e p := by
  have hp := pl.1.input_mem_of_pairMember pr
  obtain_dep ⟨y,hy,ry⟩ := sb.1.2.2 _ (pl.1.output_mem_of_pairMember pr)
  obtain_dep ⟨e,m⟩ := big.meet _ _ ((pos.1 _).mp ha).1 ((pos.1 _).mp hy).1
  have good := carried_hit Z ox hc high enum onto guide nu carry
    ((read _ _).mpr ⟨r,pr,ry⟩) m hp (ox.refl _ hp) hit
  have he := (pos.1 _).mpr ⟨m.1,hit_nonzero Z ox hc high nu enum onto hp good⟩
  obtain ⟨ea,ey⟩ := BooleanZF.meet_bounds_d pairs big.order m
  have yd := (sb.2.2 _ _ _ _ (sb.2.1 _ _ ry) qd).mpr rq
  have oe := part_order Z big (fun _ h => h) pos
  exact ⟨e,he,(pos.2 _ _).mpr ⟨he,ha,ea⟩,oe.trans _ _ _ he hy (sb.1.output_mem_of_pairMember qd)
    ((pos.2 _ _).mpr ⟨he,hy,ey⟩) yd,good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

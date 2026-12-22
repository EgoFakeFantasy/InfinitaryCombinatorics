import Formalizations.UniversalNull.ProductCharge
import Formalizations.UniversalNull.OrbitEmbedding
import Formalizations.UniversalNull.OrbitState

/-! The action need only fix the common subalgebra pointwise. It may have more fixed elements. -/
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
open Support
variable {J' U' : M.Domain}
    (act : Action_d pairs A R J₀ U) (action : Action_d pairs B H J' U')
    (orbit : OrbitMap_d pairs J₀ J' h) (baseFix : ∀ i a, ent i a I → M.mem a U)
    (sideFix : ∀ q d, ent q d G → M.mem d U')
    (hits : ∀ x, M.mem x C → ∃ γ, M.mem γ J₀ ∧
      ∃ y, ent x y γ ∧ ∃ p, M.mem p D ∧ ChargeAt_d M D V b t y p)
variable {y' a' : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DenseTiles_d / denseTiles_m (B H E f k h G) in M using I₀ :=
  ⟪∀ a ∈ E, ∃ x q i y d m, entry_sat_l(x,i,f) ∧ entry_sat_l(q,i,k) ∧
    entry_sat_l(x,y,h) ∧ entry_sat_l(q,d,G) ∧ BooleanZF.meet_sat_d(B,H,y,d,m) ∧
    entry_sat_l(m,a,H)⟫

include hw left alg part op od hb top sec right sct nt truth onto act baseFix in
theoremₛ moved_upper (xi : ent x i f) (mov : M.mem γ J₀) (xy : ent x y γ)
    (hp : M.mem p D) (at_y : ChargeAt_d M D V b t y p) :
    ∃ j, ent p j g ∧ ent j i W := by
  have hi := left.1.output_mem_of_pairMember xi
  obtain_dep ⟨a,ha,ia⟩ := sec.1.2.2 _ hi
  obtain_dep ⟨d,_,id⟩ := sct.1.2.2 _ hi
  obtain_dep ⟨j,_,pj⟩ := right.1.2.2 _ hp
  have xa := ((part.2 _ _).mp ((sec.2.2 _ _ _ _ xi ia).mpr (op.refl _ hi))).2.2
  have aa := ((act.2.2.2.2 _).mp (baseFix _ _ ia)).2 _ mov
  have ya := ((act.1 _ mov).2 _ _ _ _ xy aa).mp xa
  have at_a := charge_at_mono Z hw od hb top alg nt enum onto hp ((part.1 _).mp ha).1 ya at_y
  exact ⟨j,pj,(sct.2.2 _ _ _ _ pj id).mp (truth _ _ _ ia id _ hp at_a)⟩

include big action in
theoremₛ move_below_rectangle (mov : M.mem γ J') (yy : ent y y' γ) (dd : M.mem d U')
    (old : BooleanZF.Meet_d pairs B H y d m) (ma : ent m a H)
    (aa : ent a a' γ) (fresh : BooleanZF.Meet_d pairs B H y' d n) : ent n a' H := by
  obtain ⟨bij,move⟩ := action.1 _ mov
  obtain_dep ⟨s,hs,sn⟩ := bij.2 _ fresh.1
  obtain ⟨ny,nd⟩ := BooleanZF.meet_bounds_d pairs big.order fresh
  have fix := ((action.2.2.2.2 _).mp dd).2 _ mov
  have sm := (old.2 _ hs).mpr ⟨(move _ _ _ _ sn yy).mpr ny,(move _ _ _ _ sn fix).mpr nd⟩
  exact (move _ _ _ _ sn aa).mp
    (big.order.trans _ _ _ hs old.1 (bij.1.1.input_mem_of_pairMember aa) sm ma)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

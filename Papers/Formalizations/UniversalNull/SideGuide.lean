import Formalizations.UniversalNull.ColumnTiles
import Formalizations.UniversalNull.ChargeTruth
import Formalizations.UniversalNull.ChargeGuide

/-! Use the image of the second projected generic as the filter base in the enlarged Boolean algebra. -/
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

variable (M : Structure.{u}) in
set_predicate SideGuide_d / sideGuide_m (l G J) in M :=
  ⟪∀ d p, entry_sat_l(d,p,J) ↔ ∃ q, entry_sat_l(p,q,l) ∧ entry_sat_l(q,d,G)⟫

include sb pos pl in
theoremₛ side_guide :
    ∃ J, SideGuide_d M l G J ∧ Guide_d M X T B H o J := by
  obtainₛ U,join := ⟪E ∪ X⟫
  obtainₛ J,_gr,rule := ⟪d,p ∈ U | ∃ q, entry_sat_l(p,q,l) ∧ entry_sat_l(q,d,G)⟫ using pairs
  have read : SideGuide_d M l G J := by
    intro d p
    refine ⟨fun dp => ((rule _ _).mp dp).2.2,?_⟩
    rintro ⟨q,pq,qd⟩
    exact (rule _ _).mpr ⟨(join _).mpr (.inl (sb.1.output_mem_of_pairMember qd)),
      (join _).mpr (.inr (pl.1.input_mem_of_pairMember pq)),q,pq,qd⟩
  have pick p (hp : M.mem p X) : ∃ d, ent d p J := by
    obtain_dep ⟨q,hq,pq⟩ := pl.1.2.2 _ hp
    obtain_dep ⟨d,_,qd⟩ := sb.1.2.2 _ hq
    exact ⟨d,(read _ _).mpr ⟨q,pq,qd⟩⟩
  have mono d p a r (dp : ent d p J) (ar : ent a r J) (rp : ent r p T) : ent a d H := by
    obtain_dep ⟨q,pq,qd⟩ := (read _ _).mp dp
    obtain_dep ⟨s,rs,sa⟩ := (read _ _).mp ar
    exact ((pos.2 _ _).mp ((sb.2.2 _ _ _ _ (sb.2.1 _ _ sa) qd).mpr
      (pl.2.2.1 _ _ _ _ rs pq rp))).2.2
  refine ⟨J,read,?_,pick,?_⟩
  · intro d p dp
    obtain_dep ⟨q,pq,qd⟩ := (read _ _).mp dp
    have hd := (pos.1 _).mp (sb.1.output_mem_of_pairMember qd)
    exact ⟨hd.1,pl.1.input_mem_of_pairMember pq,hd.2⟩
  intro d p a q r dp aq hr rp rq
  obtain_dep ⟨x,xr⟩ := pick _ hr
  exact ⟨x,xr,mono _ _ _ _ dp xr rp,mono _ _ _ _ aq xr rq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

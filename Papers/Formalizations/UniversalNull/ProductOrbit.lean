import Formalizations.UniversalNull.MovingTiles
import Formalizations.UniversalNull.RectangleGain

/-! Preservation of possible positivity up to the group action for the reverse state. -/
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

include hw left sb alg part big pos inc op od ox hb top hc high sec right sct pj sj pl up nt
    truth tv onto nu agree read guide carry act action orbit baseFix sideFix hits in
theoremₛ product_orbit_hits (dense : DenseTiles_d pairs B H E f k h G) :
    ∀ a, M.mem a E → ∃ γ, M.mem γ J' ∧
      ∃ d, ent a d γ ∧ ∃ p, M.mem p X ∧ ChargeAt_d M X T c u d p := by
  intro a ha
  obtain_dep ⟨x,q,i,y,d,m,xi,qi,xy,qd,old,ma⟩ := dense _ ha
  obtain_dep ⟨γ,hγ,x',xx,p,hp,at_x⟩ := hits _ (left.1.input_mem_of_pairMember xi)
  obtain_dep ⟨s,ps,si⟩ := moved_upper Z hw left alg part op od hb top sec right sct nt truth
    enum onto act baseFix xi hγ xx hp at_x
  obtain_dep ⟨y',hy',xy'⟩ := inc.1.1.2.2 _ ((act.1 _ hγ).1.1.1.output_mem_of_pairMember xx)
  obtain_dep ⟨δ,hδ,yy⟩ := (orbit _ _ xy _).mpr ⟨x',⟨γ,hγ,xx⟩,xy'⟩
  obtain_dep ⟨a',ha',aa⟩ := (action.1 _ hδ).1.1.1.2.2 _ ((pos.1 _).mp ha).1
  obtain_dep ⟨n,fresh⟩ := big.meet _ _ hy' ((pos.1 _).mp (sb.1.output_mem_of_pairMember qd)).1
  have below := move_below_rectangle Z big action hδ yy (sideFix _ _ qd) old ma aa fresh
  have hs := right.1.output_mem_of_pairMember ps
  obtain_dep ⟨r,hr,hit⟩ := possible_rectangle Z hw sb big pos inc od ox hb top hc high right pj sj
    pl up nt tv enum onto nu agree read guide carry xy' qd fresh ps qi hs (op.refl _ hs) si at_x
  exact ⟨δ,hδ,a',aa,r,hr,charge_at_mono Z hw ox hc high big nu enum onto hr ha' below hit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

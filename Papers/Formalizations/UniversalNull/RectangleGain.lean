import Formalizations.UniversalNull.SideTruth

/-! The new coordinate can be required simultaneously with any old positive reading whose projection is compatible. -/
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
variable {i₀ : M.Domain}

include sb big pos inc hw od ox hb top hc high pj sj pl nt tv onto nu agree read guide carry in
theoremₛ rectangle_gain (xy : ent x y h) (qd : ent q d G) (m : BooleanZF.Meet_d pairs B H y d a)
    (ps : ent p s j) (pr : ent p r l) (rq : ent r q N) (hit : ChargeAt_d M D V b t x s) :
    ChargeAt_d M X T c u a p := by
  have hp := pj.1.input_mem_of_pairMember ps
  have nv := mapped_state Z hw od ox pj hb top sj hc high nt tv enum onto
  have hit' := (projection_hit Z hw od ox pj hb top sj hc high nt tv enum onto ps).mpr hit
  have at_y := (agreement_at Z hw ox hc high inc nv enum onto nu agree hp xy).mp hit'
  obtain_dep ⟨d',hd',rd⟩ := sb.1.2.2 _ (pl.1.output_mem_of_pairMember pr)
  obtain_dep ⟨m',meet⟩ := big.meet _ _ (inc.1.1.output_mem_of_pairMember xy) ((pos.1 _).mp hd').1
  have good := carried_hit Z ox hc high enum onto guide nu carry
    ((read _ _).mpr ⟨r,pr,rd⟩) meet hp (ox.refl _ hp) at_y
  obtain ⟨my,md⟩ := BooleanZF.meet_bounds_d pairs big.order meet
  have dd := ((pos.2 _ _).mp ((sb.2.2 _ _ _ _ (sb.2.1 _ _ rd) qd).mpr rq)).2.2
  exact charge_at_mono Z hw ox hc high big nu enum onto hp m.1 ((m.2 _ meet.1).mpr
    ⟨my,big.order.trans _ _ _ meet.1 ((pos.1 _).mp hd').1
      ((pos.1 _).mp (sb.1.output_mem_of_pairMember qd)).1 md dd⟩) good

include sb big pos inc hw od ox hb top hc high right pj sj pl up nt tv onto nu agree read guide carry in
theoremₛ possible_rectangle (xy : ent x y h) (qd : ent q d G) (m : BooleanZF.Meet_d pairs B H y d a)
    (si : ent s i g) (qj : ent q i₀ k) (hr : M.mem r P) (ri : ent r i W) (rj : ent r i₀ W)
    (hit : ChargeAt_d M D V b t x s) :
    ∃ p, M.mem p X ∧ ChargeAt_d M X T c u a p := by
  obtain_dep ⟨p,s',q',ps,pq,ss,qq⟩ := up.2 _ _ _ _ _ si qj hr ri rj
  exact ⟨p,pj.1.input_mem_of_pairMember ps,
    rectangle_gain Z hw sb big pos inc od ox hb top hc high pj sj pl nt tv enum onto nu agree
      read guide carry xy qd m ps pq qq
      (charge_below Z od hb top nt enum onto (right.1.input_mem_of_pairMember si)
        (pj.1.output_mem_of_pairMember ps) ss hit)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

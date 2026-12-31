import Formalizations.UniversalNull.FixedMotion
import Formalizations.UniversalNull.ActionHull
import Formalizations.UniversalNull.ChargeFamily

/-! Pass from the orbit supremum to predensity within any fibre over the fixed algebra. -/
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
open Support
variable (op : Cond_order_d M P W P) (right : Projection_d pairs D V P W g)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
    (alg : BooleanZF.Cba_d pairs B L o) (part : PositivePart_d M B L o D V)
    (act : Action_d pairs B L J U) (sec : Section_d pairs D V P W g I)
    (fix : ∀ p, M.mem p D → (M.mem p U ↔ ∃ i, ent i p I))

include right hb top alg part act sec fix in
theoremₛ fixed_spread (small : card J w) : ∃ G, MovingOver_d pairs w D V b g W G := by
  obtainₛ G,img,F,ff,read := ⟪l ∈ J ↦ m | partAut_sat_l(D,V,b,l,m)⟫ using pairs
  case total => exact fun _ hl => part_aut Z hb top alg part act hl
  case unique =>
    intro l _ m n a d
    exact aut_same Z a.1 d.1 fun x y => (a.2.2 x y).trans (d.2.2 x y).symm
  have ran : ∀ m, M.mem m G ↔ ∃ l, ent l m F := by
    intro m
    exact (img _).trans (exists_congr fun l => (read _ _).symm)
  have od := part_order Z alg (fun _ h => h) part
  refine ⟨G,?_,CantorMass.trans Z (family_size Z ff ran) small,?_,?_⟩
  · obtain_dep ⟨l,hl,_⟩ := act.2.1 b ((part.1 _).mp hb).1
    obtain_dep ⟨m,hm,_⟩ := ff.2.2 _ hl
    exact ⟨m,hm⟩
  · intro m hm
    obtain_dep ⟨l,hl,a,bb,r⟩ := (img _).mp hm
    refine ⟨a,bb,?_⟩
    intro p q i pq pi
    exact fixed_under Z right alg part act sec fix hl (a.domain _ _ pq).1 (a.domain _ _ pq).2
      ((r _ _).mp pq).2 pi
  intro p q i j pi qj ij
  have hp := right.1.input_mem_of_pairMember pi
  have hq := right.1.input_mem_of_pairMember qj
  obtain_dep ⟨x,hx,xd,px,hit⟩ := spread Z alg act part (X := U) (fun _ h _ => h) _ hp
  obtain_dep ⟨k,kx⟩ := (fix _ xd).mp hx
  have ik := (sec.2.2 _ _ _ _ pi kx).mp px
  obtain_dep ⟨s,hs,sq,si⟩ := right.2.2.2 _ _ qj _ (right.1.output_mem_of_pairMember pi) ij
  obtain_dep ⟨l,hl,v,_,pv,t,ts,tv⟩ := hit s hs ((sec.2.2 _ _ _ _ si kx).mpr ik)
  obtain_dep ⟨m,hm,lm⟩ := ff.2.2 _ hl
  have mv := ((read _ _).mp lm).2.2.2
  exact ⟨m,hm,v,(mv _ _).mpr ⟨hp,pv⟩,t,⟨ts.1,ts.2.1,od.trans t s q ts.1 hs hq ts.2.2 sq⟩,tv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

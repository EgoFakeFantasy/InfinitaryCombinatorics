import Formalizations.UniversalNull.RightAction
import Formalizations.UniversalNull.ActionHull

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
open Forest Insertion
variable (pr : Ordinary_d pairs D V F J C S)
    (ordC : Cond_order_d M C S C)
    (pf : Projection_d pairs C S D V f) (pg : Projection_d pairs C S F J g)
    (co : Coords_d M C f g) (big : Regular_d M C S A R z)
    (alg : BooleanZF.Cba_d pairs A R z) (left : Image_d M A f B) (right : Image_d M A g U)
local_alias "openAt" => fun X => (big.1 X).mp
local_alias "leAt" => big.2.2
local_alias "bounds" => BooleanZF.meet_bounds_d pairs alg.order
local_alias "step" => alg.order.trans
local_alias "meet" => BooleanZF.Meet_d pairs A R

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Shift_d / shift_m (h t F J C S A R) bound in M using I₀ :=
  ⟪∃ p q η s r l, kpair_sat_l(t,p,q) ∧ entry_sat_l(p,s,η) ∧ r ∈ F ∧
    entry_sat_l(r,s,J) ∧ entry_sat_l(r,q,J) ∧ aut_sat_l(C,S,C,l) ∧
    rightAction_sat_l(C,η,l) ∧ lift_sat_l(C,A,R,l,h)⟫

variable (small : card F w)
    (hom : ∀ p, M.mem p F → ∀ q, M.mem q F →
      ∃ η, Aut_d M F J F η ∧ ∃ s r, ent p s η ∧ M.mem r F ∧ ent r s J ∧ ent r q J)

include hw pr ordC big small hom in
theoremₛ right_generators :
    ∃ X, card X w ∧ (∀ h, M.mem h X → Aut_d M A R A h ∧ ∃ t, Shift_d pairs h t F J C S A R) ∧
      ∀ p, M.mem p F → ∀ q, M.mem q F → ∃ h t, M.mem h X ∧ KPair_d M t p q ∧
        Shift_d pairs h t F J C S A R := by
  obtainₛ T,pt := ⟪F × F⟫ using pairs
  obtain_dep ⟨Y,all⟩ := all_actions Z A R
  let ρ := ((((((Definable.nilEnv w).push R).push A).push S).push C).push J).push F
  let φ : BinarySchema 6 := {code := closedₛ[shift_m_freeClosed] shift_m}
  have read t h : φ.denote ρ t h ↔ Shift_d pairs h t F J C S A R :=
    readₛ shift_sat_l pairs Z.1 ((ρ.push t).push h)
  obtain_dep ⟨g,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := T) (Y := Y) (by
    intro t ht
    obtain_dep ⟨p,hp,q,hq,pq⟩ := (pt t).mp ht
    obtain_dep ⟨η,aut,s,r,ps,hr,rs,rq⟩ := hom p hp q hq
    obtain_dep ⟨l,al,act⟩ := right_action Z pr aut
    obtain_dep ⟨h,lift⟩ := lift_motion Z ordC big al
    exact ⟨h,(all h).mpr (auto_lift Z lift),(read t h).mpr
      ⟨p,q,η,s,r,l,pq,ps,hr,rs,rq,al,act,lift⟩⟩)
  obtainₛ X,ran := ⟪ranₛ(g)⟫
  refine ⟨X,CantorMass.trans Z (family_size Z ff ran)
    (ZF.countable_product_l pairs zf hw small small pt),?_,?_⟩
  · intro h hh
    obtain_dep ⟨t,th⟩ := (ran h).mp hh
    exact ⟨(all h).mp (ff.output_mem_of_pairMember th),t,(read t h).mp (law t h th)⟩
  intro p hp q hq
  obtain_dep ⟨t,pq⟩ := (pairs).total p q
  obtain_dep ⟨h,_,th⟩ := ff.2.2 t ((pt t).mpr ⟨p,hp,q,hq,pq⟩)
  exact ⟨h,t,(ran h).mpr ⟨t,th⟩,pq,(read t h).mp (law t h th)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

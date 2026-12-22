import Formalizations.UniversalNull.FixedSpread
import Formalizations.UniversalNull.ChargeGrid

/-! Two quotient probabilities from countable actions with a common fixed base and named states. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FixedBase_d / fixedBase_m (w P W B L o D V b g) in M using I₀ :=
  ⟪BooleanZF.cba_sat_l(B,L,o) ∧ positivePart_sat_l(B,L,o,D,V) ∧
    Insertion.projection_sat_l(D,V,P,W,g) ∧ b ∈ D ∧ (∀ p ∈ D, entry_sat_l(p,b,V)) ∧
    ∃ J U I, action_sat_l(B,L,J,U) ∧ Formula.satisfies_cardinalLessOrEqual_iff(J,w) ∧
      section_sat_l(D,V,P,W,g,I) ∧ (∀ p ∈ D, p ∈ U ↔ ∃ i, entry_sat_l(i,p,I))⟫

theoremₛ fixed_base (base : FixedBase_d pairs w P W B L o D V b g) :
    ∃ G, MovingOver_d pairs w D V b g W G := by
  obtain_dep ⟨alg,part,pr,hb,top,J,U,I,act,count,sec,fix⟩ := base
  exact fixed_spread Z pr hb top alg part act sec fix count

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate BothCharges_d / bothCharges_m () bound in M using I₀ :=
  ⟪∀ w P W A R z C S c f B L o D V b g, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(P,W,P) → fixedBase_sat_l(w,P,W,A,R,z,C,S,c,f) →
    fixedBase_sat_l(w,P,W,B,L,o,D,V,b,g) →
    (∃ N, chargeCover_sat_l(w,D,V,b,A,R,z,C,W,f,g,N)) →
    (∃ H, chargeCover_sat_l(w,C,S,c,B,L,o,D,W,g,f,H)) →
    ∀ X T j h, grid_sat_l(C,S,D,V,f,g,X,T) →
      Insertion.projection_sat_l(X,T,C,S,j) →
      (∀ x p, entry_sat_l(x,p,j) ↔ x ∈ X ∧ ∃ q, kpair_sat_l(x,p,q)) →
      Insertion.projection_sat_l(X,T,D,V,h) →
      (∀ x q, entry_sat_l(x,q,h) ↔ x ∈ X ∧ ∃ p, kpair_sat_l(x,p,q)) →
      fa_sat_l(w,C,S,c,X,T,j) ∧ fa_sat_l(w,D,V,b,X,T,h)⟫

theoremₛ both_charges (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    BothCharges_d pairs := by
  rintro w P W A R z C S c f B L o D V b g hw op l r ⟨N,cn⟩ ⟨H,ch⟩ X T j h grid pj fst ph snd
  obtain_dep ⟨G,mv⟩ := fixed_base Z l
  obtain_dep ⟨J,mw⟩ := fixed_base Z r
  obtain_dep ⟨a,pc,left,hc,high,_⟩ := l
  obtain_dep ⟨b',pd,right,hb,top,_⟩ := r
  have oc := part_order Z a (fun _ h => h) pc
  have od := part_order Z b' (fun _ h => h) pd
  refine ⟨fa_first Z grid enum onto oc od left right hc high pj fst ?_,
    charge_grid Z hw od hb top op left right mw cn a pc enum onto grid ph snd⟩
  intro Y U k rev pk co
  exact charge_grid Z hw oc hc high op right left mv ch b' pd enum onto rev pk co

def bothCharges : Sentence := ⟨bothCharges_m,bothCharges_m_freeClosed⟩

theoremₛ derives_bothCharges : Derives ZFC bothCharges := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (bothCharges_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (both_charges z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

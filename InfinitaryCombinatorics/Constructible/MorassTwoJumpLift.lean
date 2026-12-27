import InfinitaryCombinatorics.Constructible.MorassTwoRoute
import MorassTwoJumpMinimum

/-! # The jump test for small lifts and prescribed routes

Only exposed jumps are tested. If a routing problem fails, one local
test fails at or beyond the old lower height, with all prior rows
well-ordered. The converse implication is for a *specified* small
lifting problem, not for every possible routing history.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate JumpLiftLaw_d / morassTwoJumpLiftLaw_m () in M using I :=
  ⟪∀ ω κ D N U V H L θ J G, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → SmallStart_d(κ,D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) →
    Formula.satisfies_isSuccessor_iff(J,θ) → Formula.satisfies_isSuccessor_iff(G,H) →
    ((∃ R E A F T, SmallLift_d(κ,D,U,V,H,θ,J,G,R,E,A,F,T)) ↔ Jumps_d(D,U,V,H,θ))⟫

set_predicate FailedTest_d / morassTwoFailedTest_m (ω κ V P D N U H θ) in M using I :=
  ⟪BlockedRoute_d(ω,κ,V,P,D,N,U,H,θ) ∧ ∃ y ∈ θ, Le_d(N,y) ∧ AllMin_d(D,U,V,H,y) ∧
    ∃ p, Ancestors_d(V,H,y,p) ∧ ¬ JumpMin_d(D,U,V,H,p,y)⟫

set_predicate JumpRouteLaw_d / morassTwoJumpRouteLaw_m () in M using I :=
  ⟪∀ ω κ V P, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ →
    Formula.satisfies_isRegularCardinal_iff(κ) → Diagram_d(V,κ) → NarrowLevels_d(V,κ,κ) →
    ResetsThrough_d(V,κ) → SplitPlan_d(κ,V,P) →
    ((∃ E T, Routed_d(κ,V,P,E,T)) ∨ ∃ D N U H θ, FailedTest_d(ω,κ,V,P,D,N,U,H,θ))⟫

end

def jumpLiftLaw : Sentence := ⟨morassTwoJumpLiftLaw_m,morassTwoJumpLiftLaw_m_freeClosed⟩

def jumpRouteLaw : Sentence := ⟨morassTwoJumpRouteLaw_m,morassTwoJumpRouteLaw_m_freeClosed⟩

theoremₛ SmallStart_d.jump_lift_iff (start : SmallStart_d (pairs Z) κ D N U V H L θ)
    (base : Base Z ω κ) (ln : M.IsLimitOrdinal N) (jt : M.SuccessorOf J θ)
    (gh : M.SuccessorOf G H) :
    (∃ R E A F T, SmallLift_d (pairs Z) κ D U V H θ J G R E A F T) ↔ Jumps_d D U V H θ :=
  (start.lift_iff base jt gh).trans (((projectionAt_iff Z).mp start.1).jumps_iff ln)

theoremₛ BlockedRoute_d.failed_test (blocked : BlockedRoute_d (pairs Z) ω κ V P D N U H θ) :
    FailedTest_d (pairs Z) ω κ V P D N U H θ := by
  refine ⟨blocked,?_⟩
  obtain ⟨⟨_,_,_,ln,_⟩,start,_,_,_,y,yt,ny,⟨p,ap,bad⟩,before⟩ := blocked
  have ctx := (projectionAt_iff Z).mp start.1
  have minimal : ∀ e, M.mem e y → ¬ BadColumn_d D U V H e := by
    rintro e ey ⟨q,aq,fail⟩
    exact fail (before e ey q aq)
  exact ⟨y,yt,ny,before,p,ap,fun test => bad ((ctx.jump_iff ln ap minimal).mpr test)⟩

theoremₛ jump_route (base : Base Z ω κ) (st : Stage Z V κ)
    (n : NarrowLevels_d V κ κ) (r : ResetsThrough_d V κ) (plan : SplitPlan_d κ V P) :
    (∃ E T, Routed_d (pairs Z) κ V P E T) ∨
      ∃ D N U H θ, FailedTest_d (pairs Z) ω κ V P D N U H θ := by
  rcases route base st n r plan with h|⟨_,_,_,_,_,b⟩
  · exact .inl h
  exact .inr ⟨_,_,_,_,_,b.failed_test⟩

theoremₛ jumpLiftLaw_models (h : M.Models ZFC) : M.SatisfiesSentence jumpLiftLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoJumpLiftLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ D N U V H L θ J G hw wk reg p
  exact p.jump_lift_iff (Z := Z) (ω := ω) ⟨h,hw,wk,reg⟩

theoremₛ jumpRouteLaw_models (h : M.Models ZFC) : M.SatisfiesSentence jumpRouteLaw := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoJumpRouteLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ V P hw wk reg d n r p
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact jump_route base ⟨base.ord,d⟩ n r p

theoremₛ jumpLiftLaw_derives : Derives ZFC jumpLiftLaw :=
  of_models (.zf .extensionality) fun _ => jumpLiftLaw_models

theoremₛ jumpLiftLaw_in_L_derives : Derives ZF (inL jumpLiftLaw) :=
  in_L _ fun _ h => jumpLiftLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

theoremₛ jumpRouteLaw_derives : Derives ZFC jumpRouteLaw :=
  of_models (.zf .extensionality) fun _ => jumpRouteLaw_models

theoremₛ jumpRouteLaw_in_L_derives : Derives ZF (inL jumpRouteLaw) :=
  in_L _ fun _ h => jumpRouteLaw_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo

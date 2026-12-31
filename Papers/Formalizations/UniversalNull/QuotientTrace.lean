import YesMetaZFC.Model.Forcing.Boolean.QuotientProjection
import Formalizations.UniversalNull.FiniteState
import Formalizations.UniversalNull.QuotientClass

/-! Use the usual quotient forcing: positive old elements compatible
with every image of a base element in the generic filter. Only the old
algebra's finitary operations are used in the extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (M : Structure.{u})
set_predicate TraceBase_d / traceBase_m (B L Γ H) in M :=
  ⟪∀ y, y ∈ H ↔ ∃ Y ∈ B, entry_sat_l(Y,y,L) ∧ ∃ p ∈ Γ, p ∈ Y⟫

set_predicate Quotient_d / quotient_m (A R o B L Γ Q) in M :=
  ⟪∀ x, x ∈ Q ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,o) ∧
    ∀ Y ∈ B, ∀ y, entry_sat_l(Y,y,L) → (∃ p ∈ Γ, p ∈ Y) → cmp_sat_l(A,R,o,x,y)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate QuotientPrice_d / quotientPrice_m (Γ L o R A B w) bound in M using K₀ :=
  ⟪∃ Q V C S z g, quotient_sat_l(A,R,o,B,L,Γ,Q) ∧ restricted_sat_l(Q,R,V) ∧
    Forest.regular_sat_l(Q,V,C,S,z) ∧ BooleanZF.cba_sat_l(C,S,z) ∧
    probability_sat_l(w,C,S,z,g)⟫

variable {Γ : M.Domain}

theoremₛ quotient_locus (hw : M.IsOmega w) (base : Algebra_d pairs A R o)
    (quot : Quotient_d M A R o B L Γ Q) (trace : TraceBase_d M B L Γ H)
    (good : Base_d M A R o H) :
    ∃ U, Locus_d pairs A R o U Q ∧ (∀ W, M.mem W U → M.MemberSubset H W) ∧
      ∀ W, State_d pairs A R o W → M.MemberSubset H W → M.mem W U := by
  obtainₛ U,cut := ⟪W ∈ 𝒫(A) | state_sat_l(A,R,o,W) ∧ H ⊆ W⟫ using pairs
  have add W (st : State_d pairs A R o W) (sub : M.MemberSubset H W) :=
    (cut W).mpr ⟨st.1.1,st,sub⟩
  refine ⟨U,⟨fun W wu => ((cut _).mp wu).2.1,?_⟩,fun W wu => ((cut _).mp wu).2.2,add⟩
  intro x
  rw [quot x]
  constructor
  · rintro ⟨hx,nz,cmp⟩
    obtainₛ F,one := ⟪{x}⟫
    have fx : Base_d M A R o F :=
      ⟨fun y hy => ((one y).mp hy).symm ▸ hx,fun h => nz ((one _).mp h).symm,
        ⟨x,(one x).mpr rfl⟩,fun i hi j hj => ⟨x,(one x).mpr rfl,
          ((one i).mp hi).symm ▸ base.1 x hx,((one j).mp hj).symm ▸ base.1 x hx⟩⟩
    obtain ⟨W,st,sub,hw'⟩ := joint_in_model Z w A R o F H hw base fx good (by
      intro i hi y hy d m
      have ix := (one i).mp hi
      subst i
      obtain ⟨Y,yb,u,h⟩ := (trace y).mp hy
      obtain ⟨p,hp,py⟩ := cmp Y yb y u h
      have pd := (m.2 p hp.1).mpr ⟨hp.2.2,py⟩
      intro eq
      subst d
      exact hp.2.1 (base.2.2.1 p hp.1 o base.2.2.2.1 pd (base.2.2.2.2.1 p hp.1)))
    exact ⟨W,add W st hw',sub x ((one x).mpr rfl)⟩
  rintro ⟨W,wu,xw⟩
  obtain ⟨_,st,sub⟩ := (cut _).mp wu
  refine ⟨st.1.1 _ xw,fun e => st.1.2.1 (e ▸ xw),?_⟩
  intro Y yb y u h
  obtain ⟨d,dw,dx,dy⟩ := st.1.2.2.2 _ xw _ (sub y ((trace y).mpr ⟨Y,yb,u,h⟩))
  exact ⟨d,⟨st.1.1 _ dw,fun e => st.1.2.1 (e ▸ dw),dx⟩,dy⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

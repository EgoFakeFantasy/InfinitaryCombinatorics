import Formalizations.UniversalNull.ProfileWeight
import Formalizations.UniversalNull.ProfileInsert

/-! Pointwise inequalities persist on all internally finite trials. -/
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
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate SumStep_d / sumStep_m (D d j v G i u F c l m g k n f J) bound in M using K₀ :=
  ⟪weightBound_sat_l(J,f,n,k,g,m,l,c,F,u,i,G,v,j,d,D)⟫

variable (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g)
    (pF : Profile_d pairs w J F) (pG : Profile_d pairs w J G)
    (n k m l c u i v j d : Mesh Z hw)

theoremₛ weight_insert (sj : M.MemberSubset S J) (ej : M.MemberSubset E J)
    (ha : M.mem a J) (fs : fin S) (fe : fin E)
    (ins : ∀ x, M.mem x E ↔ M.mem x S ∨ x = a) (fresh : ¬ M.mem a S) :
    weight Z pf pg n k m l c ej fe = weight Z pf pg n k m l c sj fs +
      (term Z pf n ha*k + term Z pg m ha*l + c) := by
  unfold weight
  rw [total_insert Z pf n sj ej ha fs fe ins fresh,total_insert Z pg m sj ej ha fs fe ins fresh,
    size_insert Z hw fs fe ins fresh,add_mul,add_mul,add_mul,one_mul]
  ac_rfl

theoremₛ weight_empty (sj : M.MemberSubset S J) (fs : fin S) (e : ∀ a, ¬ M.mem a S) :
    weight Z pf pg n k m l c sj fs = 0 := by
  unfold weight
  rw [total_empty Z pf n sj fs e,total_empty Z pg m sj fs e,size_empty Z hw fs e]
  simp only [zero_mul,add_zero]

theoremₛ weight_iff (fs : fin S) :
    WeightBound_d pairs J f n.val k.val g m.val l.val c.val F u.val i.val G v.val j.val d.val S ↔
    ∀ sj : M.MemberSubset S J, weight Z pf pg n k m l c sj fs ≤ weight Z pF pG u i v j d sj fs := by
  constructor
  · exact fun h sj => h sj _ _ (weight_spec Z pf pg n k m l c sj fs) (weight_spec Z pF pG u i v j d sj fs)
  intro h sj x y a b
  rw [← weight_eq Z pf pg n k m l c sj fs a,← weight_eq Z pF pG u i v j d sj fs b]
  exact h sj

theoremₛ sum_bound (sub : M.MemberSubset D J) (fd : fin D)
    (le : ∀ a, ∀ ha : M.mem a J, term Z pf n ha*k + term Z pg m ha*l + c ≤
        term Z pF u ha*i + term Z pG v ha*j + d) :
    total Z pf n sub fd*k + total Z pg m sub fd*l + size Z hw fd*c ≤
        total Z pF u sub fd*i + total Z pG v sub fd*j + size Z hw fd*d := by
  let ρ := (((((((((((((((Definable.nilEnv w).push J).push f).push n.val).push k.val).push g).push
    m.val).push l.val).push c.val).push F).push u.val).push i.val).push G).push v.val).push j.val).push d.val
  let φ : UnarySchema 15 := {code := closedₛ[sumStep_m_freeClosed] sumStep_m}
  have read X : φ.denote ρ X ↔
      WeightBound_d pairs J f n.val k.val g m.val l.val c.val F u.val i.val G v.val j.val d.val X :=
    readₛ sumStep_sat_l pairs Z.1 (ρ.push X)
  have spec X (fx : fin X) := (read X).trans (weight_iff Z pf pg pF pG n k m l c u i v j d fx)
  suffices h : φ.denote ρ D from (spec D fd).mp h sub
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ D fd
  · intro X e
    have fx := ZF.finite_empty_l pairs zf hw e
    apply (spec X fx).mpr
    intro xj
    rw [weight_empty Z pf pg n k m l c xj fx e,weight_empty Z pF pG u i v j d xj fx e]
  intro X a Y fx ih ins
  by_cases h : M.mem a X
  · have eq := Z.1.eq_of_same_members Y X fun x =>
      (ins x).trans ⟨fun k => k.elim id (fun e => e.symm ▸ h),Or.inl⟩
    exact eq.symm ▸ ih
  have fy := ZF.finite_insert_l pairs zf hw fx ins
  apply (spec Y fy).mpr
  intro yj
  have xj : M.MemberSubset X J := fun x hx => yj x ((ins x).mpr (.inl hx))
  have aj := yj a ((ins a).mpr (.inr rfl))
  rw [weight_insert Z pf pg n k m l c xj yj aj fx fy ins h,
    weight_insert Z pF pG u i v j d xj yj aj fx fy ins h]
  exact add_le_add ((spec X fx).mp ih xj) (le _ aj)

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

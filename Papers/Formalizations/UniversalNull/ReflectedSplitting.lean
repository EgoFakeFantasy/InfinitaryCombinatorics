import Formalizations.UniversalNull.GroundInclusion
import YesMetaZFC.Model.Forcing.CCC.Basic

/-! The algebraic splitting property is first order in the ground
order. A filter that meets every ground dense set cannot itself be
one of the old subsets of an order with that property. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.Forcing.Boolean (Name Assignment)
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.SmallGraph YesMetaZFC.Model.Forcing.Internal
attribute [local implicit_reducible] sg_model FirstOrderSemantics.reduct
universe u

variable {B : Type u} [CompleteBooleanAlgebra B]

def SplitsBelow (B : Type u) [CompleteBooleanAlgebra B] :=
  ∀ p : B, p ≠ ⊥ → ∃ q r : B, q ≠ ⊥ ∧ r ≠ ⊥ ∧ q ≤ p ∧ r ≤ p ∧ q ⊓ r = ⊥

variable (M : Structure.{u}) in
set_predicate OrderSplits_d / orderSplits_m (D R z) in M :=
  ⟪∀ p ∈ D, ¬ Formula.satisfies_extensionalEq_iff_eq(p,z) →
    (∃ q r, below_sat_l(D,R,z,q,p) ∧ below_sat_l(D,R,z,r,p) ∧ ¬ cmp_sat_l(D,R,z,q,r))⟫

theorem ground_splits (h : SplitsBelow B) :
    OrderSplits_d sg_structure (groundCarrier B) (groundOrder B) (groundLabel (⊥ : B)) := by
  intro x hx nx
  obtain ⟨p,rfl⟩ := groundCarrier_iff.mp hx
  obtain ⟨q,r,hq,hr,a,b,c⟩ := h p (fun e => nx (congrArg groundLabel e))
  refine ⟨groundLabel q,groundLabel r,ground_below.mpr ⟨hq,a⟩,ground_below.mpr ⟨hr,b⟩,?_⟩
  rintro ⟨s,k,l⟩
  obtain ⟨t,rfl,ht,u⟩ := below_labeled (p := q) k
  exact ht (bot_unique ((le_inf u (ground_entry.mp l)).trans_eq c))

theorem ReflectedGround.splits (G : ReflectedGround B) (h : SplitsBelow B) :
    OrderSplits_d G.M G.D G.R G.z := by
  let δ := ((⟨fun _ => G.D,fun _ => G.D⟩ : Env G.M 1).push G.R).push G.z
  have tr := G.elementary _ (orderSplits_m_freeClosed
    (.bound 2 : Term 3) (.bound 1) .newest rfl rfl rfl) δ
  apply (orderSplits_sat_l G.M G.zfc.1 δ (.bound 2) (.bound 1) .newest).mp
  apply tr.mpr
  apply (orderSplits_sat_l sg_structure sg_extensional _ _ _ _).mpr
  change OrderSplits_d sg_structure (G.incl G.D) (G.incl G.R) (G.incl G.z)
  rw [G.carrier,G.order,G.zero]
  exact ground_splits h

theoremₛ split_generic_new {M : Structure.{u}} (Z : M.Models ZF)
    {D R z : M.Domain} (split : OrderSplits_d M D R z)
    {U} (g : Generic_d M D R z U) (A : M.Domain) (a : ∀ p, M.mem p A ↔ U p) : False := by
  letₛ E := ⟪p ∈ D | ¬ p ∈ A⟫
  obtain ⟨p,hp⟩ := g.inhabited
  have d : Dense_d M D R z (fun q => M.mem q E) p := by
    intro q k
    obtain ⟨r,s,l,m,n⟩ := split q k.1 k.2.1
    by_cases t : U r
    · refine ⟨s,m,(hE _).mpr ⟨m.1,fun b => ?_⟩⟩
      obtain ⟨w,hw,i,j⟩ := g.directed r s t ((a s).mp b)
      exact n ⟨w,⟨(g.proper w hw).1,(g.proper w hw).2,i⟩,j⟩
    exact ⟨r,l,(hE _).mpr ⟨l.1,fun b => t ((a r).mp b)⟩⟩
  obtain ⟨q,hq,v⟩ := g.meets p hp E d
  exact ((hE q).mp v).2 ((a q).mpr hq)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

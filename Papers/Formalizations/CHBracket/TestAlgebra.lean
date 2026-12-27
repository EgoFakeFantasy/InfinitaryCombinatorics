import Formalizations.CHBracket.StrongSource
import Formalizations.CHBracket.SetUniverse

/-!
# A finite first-order certificate for the two schemes

A family of unary predicates on U is closed under the Boolean operations
and projection along paired inputs. A separate family of graphs supplies
variables, parameters and their shifts under a binder. Both families are
sets in the ambient universe. Neither needs to belong to U.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels


section
variable (M : Structure.{1})

set_predicate Link_d / link_m (f x y) in M :=
  ⟪∃ z ∈ f, kpair_sat_l(z,x,y)⟫

set_predicate Nested_d / nested_m (f x y z) in M :=
  ⟪∃ t, kpair_sat_l(t,x,y) ∧ link_sat_l(f,t,z)⟫

set_predicate Variables_d / variables_m (U F) in M :=
  ⟪(∃ f ∈ F, ∀ x ∈ U, link_sat_l(f,x,x)) ∧
    (∀ c ∈ U, ∃ f ∈ F, ∀ x ∈ U, link_sat_l(f,x,c)) ∧
    (∃ f ∈ F, ∀ x ∈ U, ∀ y ∈ U, nested_sat_l(f,x,y,x)) ∧
    (∀ f ∈ F, ∃ g ∈ F, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      link_sat_l(f,y,z) → nested_sat_l(g,x,y,z))⟫

set_predicate Atomic_d / atomic_m (U F D) in M :=
  ⟪∀ f ∈ F, ∀ g ∈ F, ∃ A ∈ D, ∃ B ∈ D, ∃ C ∈ D, ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
    link_sat_l(f,x,y) → link_sat_l(g,x,z) →
      (x ∈ A ↔ y ∈ z) ∧ (x ∈ B ↔ Formula.satisfies_extensionalEq_iff_eq(y,z)) ∧
        (x ∈ C ↔ y ⊆ z)⟫

set_predicate Operations_d / operations_m (U D) in M :=
  ⟪(∀ A ∈ D, ∃ B ∈ D, ∀ x ∈ U, x ∈ B ↔ ¬ x ∈ A) ∧
    (∀ A ∈ D, ∀ B ∈ D, ∃ C ∈ D, ∀ x ∈ U, x ∈ C ↔ x ∈ A ∧ x ∈ B) ∧
    (∀ A ∈ D, ∃ B ∈ D, ∀ x ∈ U, x ∈ B ↔ ∃ y ∈ U, link_sat_l(A,y,x))⟫

set_predicate Instances_d / instances_m (U D) in M :=
  ⟪(∀ P ∈ D, ∀ A ∈ U, ∃ B ∈ U, ∀ x, x ∈ B ↔ x ∈ A ∧ x ∈ P) ∧
    (∀ P ∈ D, ∀ A ∈ U, (∀ x ∈ A, ∃ y ∈ U, link_sat_l(P,y,x)) →
      ∃ B ∈ U, ∀ x ∈ A, ∃ y ∈ B, link_sat_l(P,y,x))⟫

set_predicate Schemes_d / schemes_m (U) in M :=
  ⟪∃ F D, variables_sat_l(U,F) ∧ atomic_sat_l(U,F,D) ∧
    operations_sat_l(U,D) ∧ instances_sat_l(U,D)⟫

end

theorem unordered_iff (p x y : Z) :
    Pair_d sets p x y ↔ p = ({x,y} : Z) :=
  ⟨fun h => ZFSet.ext fun z => (h z).trans ZFSet.mem_pair.symm,
    by rintro rfl;exact fun _ => ZFSet.mem_pair⟩

theorem kpair_iff (p x y : Z) : KPair_d sets p x y ↔ p = ZFSet.pair x y := by
  constructor
  · rintro ⟨s,t,a,b,c⟩
    have e : s = ({x} : Z) := ZFSet.ext fun z => (a z).trans ZFSet.mem_singleton.symm
    rw [(unordered_iff _ _ _).mp c,(unordered_iff _ _ _).mp b,e]
    rfl
  rintro rfl
  exact ⟨{x},{x,y},fun _ => ZFSet.mem_singleton,fun _ => ZFSet.mem_pair,fun _ => ZFSet.mem_pair⟩

theorem link_iff (f x y : Z) : Link_d sets f x y ↔ ZFSet.pair x y ∈ f := by
  simp only [Link_d,kpair_iff]
  exact ⟨fun ⟨_,t,e⟩ => e ▸ t,fun t => ⟨_,t,rfl⟩⟩

theorem nested_iff (f x y z : Z) :
    Nested_d sets f x y z ↔ (ZFSet.pair x y).pair z ∈ f := by
  simp only [Nested_d,kpair_iff,link_iff,exists_eq_left]

end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

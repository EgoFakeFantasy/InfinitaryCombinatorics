import Formalizations.CHBracket.JointLimit

/-!
# Joint reading of the inherited collapse function

At a slot which occurs, any single stage using it suffices on a
neighbourhood. At a slot which never occurs, the neighbourhood
decision guarantees the default throughout that neighbourhood.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

variable {I : Type} [LinearOrder I] [Nonempty I]
open Plan
namespace Sequence
variable (F : A Λ → Sequence I E)

variable [WellFoundedLT Γ]

omit [LinearOrder Λ] in
theorem joint_pay (v : ∀ j, Varying (fun x => (F x).a j)) (h : LocalProtection F)
    (used : ∀ a, Flat fun x => ∃ j, a ∈ ((F x).a j).dom) (i ν) :
    Flat fun z : A Λ × A Γ => (F z.1).payment i ν z.2 := by
  intro z
  by_cases some : ∃ j, (i,ν) ∈ ((F z.1).a j).dom
  · obtain ⟨j,e⟩ := some
    have co : Continuous fun x : A Λ × A Γ => (F x.1).addr j x.2 := by
      refine (v j).inverse continuous_fst ?_
      simp only [addr_eq]
      exact joint F v h
    filter_upwards [(v j).dom.comp continuous_fst z,
      ((v j).fl i ν).comp (continuous_fst.prodMk co) z] with w u k
    have m : (i,ν) ∈ ((F w.1).a j).dom := by
      rw [show ((F w.1).a j).dom = ((F z.1).a j).dom from u]
      exact e
    rw [← (F w.1).pay_eq m,← (F z.1).pay_eq e]
    exact k
  filter_upwards [(used (i,ν)).comp continuous_fst z] with w e
  have no : ¬ ∃ j, (i,ν) ∈ ((F w.1).a j).dom := fun u => some (Eq.mp e u)
  simp only [payment,dite_eq_right no,dite_eq_right some]

variable [Countable I]

theorem joint_fusion (p : Full D) (v : ∀ j, Varying (fun x => (F x).a j))
    (h : LocalProtection F) (used : ∀ a, Flat fun x => ∃ j, a ∈ ((F x).a j).dom) :
    ∃ r : Family D E ⊤, r.base = p ∧
      (∀ R : Restriction E, (∀ x j, R.Holds ((F x).a j)) → ∀ x, R.Holds (r.tail x)) ∧
      ∀ x (q : Full E) g,
      (∀ᶠ j in atTop, Pure g q ((F x).a j)) → Pure g q (r.tail x) := by
  have sm : (⋃ x, (F x).fusion.supp).Countable := by
    change (⋃ x, ⋃ j, ((F x).a j).supp).Countable
    rw [iUnion_comm]
    exact countable_iUnion fun j => (v j).supp.countable_union (fun _ => Plan.small _)
  have ct : (⋃ x, (F x).fusion.dom).Countable := by
    change (⋃ x, ⋃ j, ((F x).a j).dom).Countable
    rw [iUnion_comm]
    exact countable_iUnion fun j => (v j).dom.countable_union (fun _ => Plan.count _)
  obtain ⟨r,e,k,d⟩ := Family.complete_restricted p (fun x => (F x).fusion) sm ct (joint F v h)
    (joint_pay F v h used)
  exact ⟨r,e,fun R g => d R (fun x => (F x).preserves_support (g x)),fun x _ g u => ((F x).retain u).trans (k x g)⟩

end Sequence

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

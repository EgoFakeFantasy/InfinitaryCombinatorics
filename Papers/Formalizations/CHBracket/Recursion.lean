import Formalizations.CHBracket.Statement
import Mathlib.Order.Filter.Basic

/-!
# Diagonal recursion with separate countable fusions (Proposition 7.3)

At stage η a new vertex is chosen using the fusion ending at η. Every
longer target λ has its own history of pure extensions. We intersect
the sets of eligible vertices for **all** these targets before choosing
the vertex. No descending sequence of length ω₁ needs a lower bound.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Filter Cardinal
open scoped Classical
noncomputable section

theorem pred_countable (η : OmegaOne) : (Iio η).Countable := by
  have lt : #(Iio η) < ℵ₁ := lt_ord.mp (Ordinal.typein_lt_self η)
  exact le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp lt)

abbrev Past (η : OmegaOne) (Q : Type*) := ↥(Iio η) → Q

def earlier {Q : Type*} {η : OmegaOne} (f : Past η Q) (i : Iio η) : Past i.val Q :=
  fun j => f ⟨j.val,lt_trans (mem_Iio.mp j.property) (mem_Iio.mp i.property)⟩

/-- Dependent choice with the whole earlier history available. -/
theorem select_history {Q : Type*} [Nonempty Q]
    (R : ∀ η : OmegaOne, Past η Q → Q → Prop)
    (step : ∀ η p, (∀ i : Iio η, R i.val (earlier p i) (p i)) → ∃ x, R η p x) :
    ∃ f : OmegaOne → Q, ∀ η, R η (fun i => f i.val) (f η) := by
  let choose (η : OmegaOne) (p : Past η Q) :=
    if h : ∃ x, R η p x then h.choose else Classical.arbitrary Q
  let go (η : OmegaOne) (h : ∀ i, i < η → Q) := choose η (fun i => h i.val i.property)
  have wf : WellFounded (fun x y : OmegaOne => x < y) := wellFounded_lt
  let f := wf.fix (C := fun _ => Q) go
  have unfold_f (η) : f η = choose η (fun i => f i.val) := WellFounded.fix_eq wf go η
  refine ⟨f,fun η => ?_⟩
  induction η using wf.induction with
  | h η ih =>
    have ok := step η (fun i => f i.val) (fun i => ih _ i.property)
    rw [unfold_f η]
    exact (show R η _ (choose η _) by
      unfold choose
      rw [dite_eq_left ok]
      exact ok.choose_spec)

variable {Q G V : Type} [Preorder Q] [LinearOrder V]

/-- At a limit the retained protected restrictions must agree with
the whole uninterrupted protected part of the history. This also
prevents a free extra strengthening between two adjacent moves. -/
structure Fused (R : G → Q → Q → Prop) (q : Q) {η : OmegaOne}
    (a b : Past η Q) (r : Q) : Prop where
  init : r ≤ q
  chain : ∀ i, r ≤ b i
  keep : ∀ i g, (∀ j ≥ i, R g (a j) (b j)) → R g (a i) r

/-- The guard may depend on the final target, every previous support,
and the present condition. -/
structure FusionRule (Q G : Type) [Preorder Q] where
  pure : G → Q → Q → Prop
  sub : ∀ {g q r}, pure g q r → r ≤ q
  guard : ∀ (_goal η : OmegaOne), Past η Q → Q → G
  close : ∀ {goal η : OmegaOne}, η ≤ goal → ∀ q : Q, ∀ a b : Past η Q,
    (∀ i, Fused pure q (earlier a i) (earlier b i) (a i)) →
    (∀ i, pure (guard goal i.val (earlier a i) (a i)) (a i) (b i)) →
    ∃ r, Fused pure q a b r

/-- The conditions on vertices and the demands on the terminal point
are separate predicates. The latter are inherited by strengthening. -/
structure Diagonal (V Q G : Type) [LinearOrder V] [Preorder Q] where
  rule : FusionRule Q G
  start : OmegaOne → Q
  large : Filter V
  common : ∀ L : OmegaOne → Set V, (∀ j, L j ∈ large) → (⋂ j, L j) ∈ large
  valid : V → Prop
  target : OmegaOne → V → Prop
  edge : V → V → Prop
  demand : V → Q → Prop
  mono : ∀ v q r, r ≤ q → demand v q → demand v r
  add : ∀ j, ∀ q ≤ start j, ∀ g, {v | valid v → ∃ r, rule.pure g q r ∧ demand v r} ∈ large
  reflect_point : ∀ η, ∀ h : Past η V, ∀ q ≤ start η, (∀ i, demand (h i) q) →
    ∀ L ∈ large, ∃ v ∈ L, valid v ∧ target η v ∧ ∀ i, h i < v ∧ edge (h i) v

namespace Diagonal
variable (D : Diagonal V Q G)

structure Move (V Q : Type) where
  vertex : V
  pre : OmegaOne → Q
  post : OmegaOne → Q

structure Legal (η : OmegaOne) (p : Past η (Move V Q)) (m : Move V Q) : Prop where
  valid : D.valid m.vertex
  target : D.target η m.vertex
  links : ∀ i, (p i).vertex < m.vertex ∧ D.edge (p i).vertex m.vertex
  fusion : ∀ j ≥ η, Fused D.rule.pure (D.start j) (fun i => (p i).pre j)
    (fun i => (p i).post j) (m.pre j)
  extend : ∀ j > η, D.rule.pure
    (D.rule.guard j η (fun i => (p i).pre j) (m.pre j)) (m.pre j) (m.post j) ∧
    D.demand m.vertex (m.post j)

theorem limit {η : OmegaOne} {p : Past η (Move V Q)}
    (past : ∀ i, D.Legal i.val (earlier p i) (p i)) (j : OmegaOne) (le : η ≤ j) :
    ∃ q, Fused D.rule.pure (D.start j) (fun i => (p i).pre j) (fun i => (p i).post j) q := by
  refine D.rule.close le _ (fun i => (p i).pre j) (fun i => (p i).post j) ?_ ?_
  · exact fun i => (past i).fusion j ((mem_Iio.mp i.property).le.trans le)
  exact fun i => ((past i).extend j ((mem_Iio.mp i.property).trans_le le)).1

theorem advance (η : OmegaOne) (p : Past η (Move V Q))
    (past : ∀ i, D.Legal i.val (earlier p i) (p i)) : ∃ m, D.Legal η p m := by
  have limits (j : OmegaOne) : ∃ q, η ≤ j →
      Fused D.rule.pure (D.start j) (fun i => (p i).pre j) (fun i => (p i).post j) q := by
    by_cases l : η ≤ j
    · obtain ⟨q,hq⟩ := D.limit past j l
      exact ⟨q,fun _ => hq⟩
    exact ⟨D.start j,fun e => (l e).elim⟩
  choose pre hp using limits
  let g (j : OmegaOne) := D.rule.guard j η (fun i => (p i).pre j) (pre j)
  let L (j : OmegaOne) := {v | η < j → D.valid v →
    ∃ r, D.rule.pure (g j) (pre j) r ∧ D.demand v r}
  have old (j) : L j ∈ D.large := by
    by_cases lt : η < j
    · exact mem_of_superset (D.add j _ (hp j lt.le).init (g j)) (fun _ h _ => h)
    exact mem_of_superset univ_mem (fun _ _ h => (lt h).elim)
  have ready (i : Iio η) : D.demand (p i).vertex (pre η) :=
    D.mono _ _ _ ((hp η le_rfl).chain i) ((past i).extend η i.property).2
  obtain ⟨v,hv,valid,targ,linked⟩ := D.reflect_point η (fun i => (p i).vertex)
    (pre η) (hp η le_rfl).init ready _ (D.common L old)
  have after (j) : ∃ r, η < j → D.rule.pure (g j) (pre j) r ∧ D.demand v r := by
    by_cases lt : η < j
    · obtain ⟨r,hr⟩ := mem_iInter.mp hv j lt valid
      exact ⟨r,fun _ => hr⟩
    exact ⟨pre j,fun e => (lt e).elim⟩
  choose post hpost using after
  exact ⟨⟨v,pre,post⟩,valid,targ,linked,hp,hpost⟩

/-- The selected sequence has the actual uncountable length, with
constraints for every pair of different indices in their given order. -/
theorem sequence [Nonempty V] : ∃ s : OmegaOne → V, StrictMono s ∧
    (∀ i, D.valid (s i) ∧ D.target i (s i)) ∧ ∀ i j, i < j → D.edge (s i) (s j) := by
  have : Nonempty (Move V Q) := ⟨⟨Classical.arbitrary V,D.start,D.start⟩⟩
  obtain ⟨f,h⟩ := select_history D.Legal D.advance
  exact ⟨fun i => (f i).vertex,fun i j l => ((h j).links ⟨i,l⟩).1,
    fun i => ⟨(h i).valid,(h i).target⟩,fun i j l => ((h j).links ⟨i,l⟩).2⟩

end Diagonal
end
end InfinitaryCombinatorics.Formalizations.CHBracket

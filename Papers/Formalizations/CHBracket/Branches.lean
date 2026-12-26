import Formalizations.CHBracket.Recursion
import Formalizations.CHBracket.Graph
import InfinitaryCombinatorics.Forcing.ProductProjection

/-!
# Finite decisions below protected conditions

The same pure-extension operation is used in all the decisions.
`possible` records the compact address support of a condition;
`outcome` records the joint address and colour support for an old vertex.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Filter Forcing
noncomputable section

variable {Q G V C : Type} [Preorder Q]

structure Fronts (Q G : Type) [Preorder Q] where
  rule : FusionRule Q G
  Face : G → Type
  [finite : ∀ g, Finite (Face g)]
  atFace : ∀ g, Face g → Q → Q
  sub : ∀ g σ q, atFace g σ q ≤ q
  keep : ∀ {g q r}, rule.pure g q r → ∀ σ, atFace g σ r ≤ atFace g σ q
  refl : ∀ g q, rule.pure g q q
  trans : ∀ {g p q r}, rule.pure g p q → rule.pure g q r → rule.pure g p r
  paste : ∀ g σ q, ∀ r ≤ atFace g σ q, ∃ t, rule.pure g q t ∧ atFace g σ t ≤ r

attribute [instance] Fronts.finite

namespace Fronts
variable (F : Fronts Q G)

/-- A finite list of open dense tasks may be addressed in any order. -/
theorem tasks {A : Type} [Finite A] {p : Q} {g : G} (R : A → Q → Prop)
    (down : ∀ a q r, F.rule.pure g q r → R a q → R a r)
    (dense : ∀ a q, F.rule.pure g p q → ∃ r, F.rule.pure g q r ∧ R a r) :
    ∃ r, F.rule.pure g p r ∧ ∀ a, R a r := by
  have aux (s : Set A) (hs : s.Finite) :
      ∃ r, F.rule.pure g p r ∧ ∀ a ∈ s, R a r := by
    induction s, hs using Set.Finite.induction_on with
    | empty => exact ⟨p,F.refl _ _,fun _ h => h.elim⟩
    | @insert a s _ _ ih =>
      obtain ⟨q,hq,old⟩ := ih
      obtain ⟨r,hr,new⟩ := dense a q hq
      refine ⟨r,F.trans hq hr,fun i hi => ?_⟩
      rcases mem_insert_iff.mp hi with rfl|h
      · exact new
      exact down i _ _ hr (old i h)
  simpa using aux univ finite_univ

theorem decide (g : G) (p : Q) (R : Q → Prop)
    (down : ∀ q r, r ≤ q → R q → R r)
    (dense : ∀ q ≤ p, ∃ r ≤ q, R r) :
    ∃ r, F.rule.pure g p r ∧ ∀ σ, R (F.atFace g σ r) := by
  apply F.tasks (fun σ q => R (F.atFace g σ q))
  · exact fun σ _ _ l => down _ _ (F.keep l σ)
  intro σ q l
  obtain ⟨r,le,hr⟩ := dense _ ((F.sub g σ q).trans (F.rule.sub l))
  obtain ⟨t,lt,ht⟩ := F.paste _ _ _ _ le
  exact ⟨t,lt,down _ _ ht hr⟩

end Fronts

/-- Conditions have their actual possible address sets. Every displayed
address has refinements in all of its basic neighbourhoods. -/
structure Chart (Q : Type) [Preorder Q] where
  possible : Q → Set Z
  mono : Monotone possible
  away : ∀ q x, ∃ y ∈ possible q, y.1 ≠ x
  locate : ∀ q, ∀ y ∈ possible q, ∀ n, ∃ r ≤ q, ∀ z ∈ possible r, Close n y z

def Chart.inside (P : Chart Q) (q : Q) (x : Z) (n : ℕ) : Prop :=
  ∀ y ∈ P.possible q, Close n x y

structure Observations (V Q G C : Type) [Preorder Q] where
  front : Fronts Q G
  chart : Chart Q
  active : V → Prop
  label : V → Z
  outcome : V → Q → Set (Z × C)
  mono : ∀ v, Monotone (outcome v)
  proj : ∀ v q, ∀ a ∈ outcome v q, a.1 ∈ chart.possible q
  cover : ∀ v q g, ∀ a ∈ outcome v q, ∃ σ, a ∈ outcome v (front.atFace g σ q)

/-- A colour partition of the product. -/
structure ProductPartition (Q C : Type) [Preorder Q] where
  val : C → Completion (Q × Q)
  total : (⨆ e, val e) = ⊤
  disjoint : ∀ e e', e ≠ e' → val e ⊓ val e' = ⊥

namespace ProductPartition

variable (A : ProductPartition Q C) (P : Chart Q)

def event (D : Set C) : Completion (Q × Q) := ⨆ e ∈ D, A.val e

def Rectangle (x y : Z) (e : C) (n : ℕ) : Prop :=
  ∀ p q, P.inside p x n → P.inside q y n → cone (p,q) ≤ A.val e

def Local (f : Z → Z → C) : Prop :=
  ∀ x y, x.1 ≠ y.1 → ∃ n, A.Rectangle P x y (f x y) n

theorem val_le {D : Set C} {e : C} (he : e ∈ D) : A.val e ≤ A.event D :=
  le_iSup_of_le e (le_iSup_of_le he le_rfl)

theorem rectangle_unique {x y : Z} {e e' : C} {n m : ℕ}
    (exist : ∀ z k, ∃ p, P.inside p z k)
    (a : A.Rectangle P x y e n) (b : A.Rectangle P x y e' m) : e = e' := by
  obtain ⟨p,hp⟩ := exist x (max n m)
  obtain ⟨q,hq⟩ := exist y (max n m)
  have l := a p q (fun _ h => (hp _ h).shorten (le_max_left _ _))
    (fun _ h => (hq _ h).shorten (le_max_left _ _))
  have r := b p q (fun _ h => (hp _ h).shorten (le_max_right _ _))
    (fun _ h => (hq _ h).shorten (le_max_right _ _))
  exact not_not.mp fun ne => cone_pos _ (bot_unique ((le_inf l r).trans_eq (A.disjoint _ _ ne)))

theorem reads {f : Z → Z → C} (exist : ∀ z k, ∃ p, P.inside p z k)
    (locality : A.Local P f) : Reads f := by
  intro x y ne
  obtain ⟨k,hk⟩ := locality x y ne
  obtain ⟨n,hn⟩ := Function.ne_iff.mp ne
  let m := max k (n+1)
  refine ⟨m,fun a b ha ua hb ub => ?_⟩
  have nm : n < m := le_max_right k (n+1)
  have diff : a.1 ≠ b.1 := fun h =>
    hn ((ha n nm).trans ((congrFun h n).trans (hb n nm).symm))
  obtain ⟨l,hl⟩ := locality a b diff
  refine A.rectangle_unique P exist hl (n := l) (m := k) ?_
  have km : k ≤ m := le_max_left _ _
  intro p q hp hq
  exact hk p q (fun _ h => (Close.shorten ⟨ha,ua⟩ km).trans (hp _ h))
    (fun _ h => (Close.shorten ⟨hb,ub⟩ km).trans (hq _ h))

end ProductPartition

/-- The conclusion of the transfer lemma, stated in terms of an
individual cylinder, an arbitrary subset W of the finite front, and
the union of the desired product colours. -/
def Transfers (O : Observations V Q G C) (U : Filter V) (A : ProductPartition Q C) : Prop :=
  ∀ (g : G) (q : Q) (W : Set (O.front.Face g)) (D : Set C) (x : Z) (n : ℕ),
    (∀ σ ∈ W, ∀ p, O.chart.inside p x n →
      cone (p,O.front.atFace g σ q) ≤ A.event D) →
    ∀ᶠ i in U, O.active i → Close n x (O.label i) →
      ∃ t, O.front.rule.pure g q t ∧ ∀ σ ∈ W,
        ∀ a ∈ O.outcome i (O.front.atFace g σ t), a.2 ∈ D

end
end InfinitaryCombinatorics.Formalizations.CHBracket

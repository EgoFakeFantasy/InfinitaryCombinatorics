import Formalizations.CHBracket.Shape
import Formalizations.CHBracket.Selector

/-!
# Small intersections and reflection through a Boolean quotient

The only completeness used here is preservation of intersections
with at most ℵ₁ factors. Surjectivity will not be assumed. In the
application it suffices to have representatives for condition cones.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Cardinal Forcing
noncomputable section
variable {V P : Type} [Preorder P]

/-- Closure expressed below every condition, equally applicable to
nontrivial events and to sets of full measure. -/
def SmallComplete (h : Measure V P) : Prop :=
  ∀ {A : Type}, #A ≤ ℵ₁ → ∀ p (s : A → V → Prop),
    (∀ a, Holds h p (s a)) → Holds h p (fun i => ∀ a, s a i)

def HasCones (h : Measure V P) : Prop := ∀ p, ∃ S, h S = cone p

def UnboundedAt (h : Measure V P) [LinearOrder V] : Prop :=
  ∀ p i, Holds h p (fun j => i < j)

def largeFilter (h : Measure V P) : Filter V where
  sets := {S | h S = ⊤}
  univ_sets := map_top h
  sets_of_superset := fun {_ _} e l => top_unique (e.ge.trans (OrderHomClass.mono h l))
  inter_sets := fun {a b} e f => by
    change h (a ⊓ b) = ⊤
    rw [map_inf,show h a = ⊤ from e,show h b = ⊤ from f,inf_top_eq]

variable {h : Measure V P} {p : P} {s t : V → Prop}

theorem large_iff : (∀ᶠ i in largeFilter h, s i) ↔ ∀ p, Holds h p s := by
  change h {i | s i} = ⊤ ↔ _
  exact ⟨fun e _ => le_top.trans_eq e.symm,fun e => top_unique (order_on_cones fun p _ => e p)⟩

theorem large_imp (u : ∀ p, Holds h p s → Holds h p t) :
    ∀ᶠ i in largeFilter h, s i → t i := by
  have le : h {i | s i} ≤ h {i | t i} := order_on_cones u
  change h {i | s i → t i} = ⊤
  have eq : {i | s i → t i} = {i | s i}ᶜ ⊔ {i | t i} :=
    Set.ext fun _ => imp_iff_not_or
  rw [eq,map_sup,map_compl']
  exact top_unique ((compl_sup_eq_top (x := h {i | s i})).ge.trans (sup_le_sup_left le _))

theorem SmallComplete.common (H : SmallComplete h) : Common (largeFilter h) := by
  intro L hL
  change ∀ᶠ i in largeFilter h, i ∈ ⋂ j, L j
  refine large_iff.mpr fun p => ?_
  exact (H size_one.le p (fun a i => i ∈ L a)
    (fun a => (large_iff.mp (show ∀ᶠ i in largeFilter h, i ∈ L a from hL a)) p)).mono
    fun _ e => mem_iInter.mpr e

theorem SmallComplete.countable (H : SmallComplete h) {A : Type} [Countable A]
    {f : A → V → Prop} (u : ∀ a, Holds h p (f a)) :
    Holds h p (fun i => ∀ a, f a i) :=
  H (mk_le_aleph0.trans aleph0_lt_aleph_one.le) p f u

/-- All countably many forbidden cells may be simultaneously removed
under p. The statement allows conditioning on an active domain s. -/
theorem SmallComplete.cell (H : SmallComplete h) {A : Type} [Countable A]
    (k : V → A) (u : Holds h p s) :
    Holds h p (fun i => cone p ⊓ h {j | s j ∧ k j = k i} ≠ ⊥) := by
  have aux (a : A) : Holds h p (fun i => k i = a →
      cone p ⊓ h {j | s j ∧ k j = a} ≠ ⊥) := by
    by_cases e : cone p ⊓ h {j | s j ∧ k j = a} = ⊥
    · have v : Holds h p (fun i => ¬ (s i ∧ k i = a)) := by
        change cone p ≤ h {j | s j ∧ k j = a}ᶜ
        rw [map_compl']
        exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr e.le)
      exact (u.and v).mono fun _ hx he => (hx.2 ⟨hx.1,he⟩).elim
    exact Holds.all fun _ _ => e
  exact (H.countable aux).mono fun i e => e _ rfl

theorem Holds.of_dense (u : ∀ q ≤ p, ∃ r ≤ q, Holds h r s) : Holds h p s :=
  cone_le_of_dense u

theorem Holds.witness_below (u : Holds h p s)
    (small : cone p ⊓ h {j | t j} ≠ ⊥) : ∃ i, s i ∧ t i := by
  obtain ⟨_,⟨r,rfl⟩,l⟩ := cone_dense.2 _ small
  have hs : Holds h r s := (l.trans inf_le_left).trans u
  exact (hs.and (l.trans inf_le_right)).witness

/-- For a cover by events dense under p, at least one
representative occurs at almost every index below p. -/
theorem Holds.some {A : Type} (f : A → V → Prop)
    (u : ∀ q ≤ p, ∃ r ≤ q, ∃ a, Holds h r (f a)) :
    Holds h p (fun i => ∃ a, f a i) := by
  apply Holds.of_dense
  intro q l
  obtain ⟨r,hr,a,ha⟩ := u q l
  exact ⟨r,hr,ha.mono fun _ e => ⟨a,e⟩⟩

end
end InfinitaryCombinatorics.Formalizations.CHBracket

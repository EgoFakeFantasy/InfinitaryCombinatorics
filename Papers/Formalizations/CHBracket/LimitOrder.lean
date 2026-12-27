import Formalizations.CHBracket.GeometricOrder

/-!
# The order at a limit cut is determined below it

Support markers and unused slots can be enlarged freely. After that
enlargement each conic comparison becomes actual extension. Uniqueness
of the earlier addresses makes their pointwise union an address at the
limit.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s t u : WithTop Λ}

namespace Plan

variable {n : ℕ} {S : Finset Λ} {p q r : Full D}

variable {α : Type} {f : α → WithTop Λ}
  (cof : ∀ i : Λ, (i : WithTop Λ) < t → ∃ j, (i : WithTop Λ) < f j)

theorem enlarge (q p : Plan D t) :
    ∃ r ≤ q, p.supp ⊆ r.supp ∧ p.dom ⊆ r.dom := by
  let r : Plan D t :=
    { q with
      supp := q.supp ∪ p.supp
      small := q.small.union p.small
      bounded := fun i e => e.elim (q.bounded i) (p.bounded i)
      fixed := fun i e => q.fixed i (fun h => e (.inl h))
      dom := q.dom ∪ p.dom
      count := q.count.union p.count
      active := fun a h => h.elim (fun e => .inl (q.active _ e)) (fun e => .inr (p.active _ e))
      unused := fun i ν h => q.unused i ν (fun e => h (.inl e)) }
  exact ⟨r,⟨subset_union_left,subset_union_left,fun x => ⟨x,rfl,fun _ _ _ => rfl⟩⟩,
    subset_union_right,subset_union_right⟩

include cof

theorem le_at_limit {q p : Plan D t} (l : ∀ j, q.cut (f j) ≤ p.cut (f j)) : q ≤ p := by
  refine ⟨?_,?_,fun x => ?_⟩
  · intro i h
    obtain ⟨j,e⟩ := cof _ (p.bounded _ h)
    exact (Extends.supp (l j) ⟨h,e⟩).1
  · intro a h
    obtain ⟨j,e⟩ := cof _ (p.bounded _ (p.active a h))
    exact (Extends.dom (l j) ⟨h,e⟩).1
  let y (i : Λ) : X := if h : (i : WithTop Λ) < t then pull (l (cof i h).choose) x i else x i
  have row (j : α) (i : Λ) (h : (i : WithTop Λ) < f j) :
      p.f (pull (l j) x) i = q.f x i := by
    rw [← p.cut_f h,apply_pull,q.cut_f h]
  have same (j : α) (i : Λ) (u : (i : WithTop Λ) < t) (v : (i : WithTop Λ) < f j) :
      Same i y (pull (l j) x) := by
    intro k le
    have kt := (WithTop.coe_le_coe.mpr le).trans_lt u
    have e := (cof k kt).choose_spec
    have he : Same k (p.f (pull (l (cof k kt).choose) x)) (p.f (pull (l j) x)) := by
      intro a ha
      rw [row _ a ((WithTop.coe_le_coe.mpr ha).trans_lt e),
        row _ a ((WithTop.coe_le_coe.mpr (ha.trans le)).trans_lt v)]
    exact (dite_eq_left kt).trans (p.chart.atCut.mp he k le_rfl)
  refine ⟨y,?_,?_⟩
  · funext i
    by_cases u : (i : WithTop Λ) < t
    · obtain ⟨j,v⟩ := cof i u
      exact (p.chart.apply (same _ _ u v)).trans (row _ i v)
    rw [p.fixed _ (fun e => u (p.bounded _ e)),q.fixed _ (fun e => u (q.bounded _ e))]
    exact dite_eq_right u
  intro i ν h
  have u := p.bounded _ (p.active _ h)
  obtain ⟨j,v⟩ := cof i u
  rw [p.early i ν _ _ (same j i u v),← p.cut_pay v,pay_pull (l j) x i ν ⟨h,v⟩,q.cut_pay v]

theorem cone_limit {q p : Plan D t} (below : ∀ j, f j ≤ t) :
    cone q ≤ cone p ↔ ∀ j, cone (q.cut (f j)) ≤ cone (p.cut (f j)) := by
  refine ⟨fun h j => cone_at h (below j),fun h => cone_le_of_dense fun a aq => ?_⟩
  obtain ⟨r,ra,supp,dom⟩ := enlarge a p
  refine ⟨r,ra,cone_mono (le_at_limit cof fun j => ?_)⟩
  exact geometric ((cone_mono (cut_mono (ra.trans aq) _)).trans (h j))
    (fun _ e => ⟨supp e.1,e.2⟩) (fun _ e => ⟨dom e.1,e.2⟩)

end Plan

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

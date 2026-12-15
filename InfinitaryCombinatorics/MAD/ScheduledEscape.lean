import InfinitaryCombinatorics.MAD.FirstExit
import InfinitaryCombinatorics.MAD.EarlyTraces

/-!
# Counting positive crossings with P(𝔟,𝔰)

A target with many different first-exit levels would have a
witness row. Earlier exits in that row cost only finitely many
points of each relevant member. A test placed on this row splits
the target strictly before its actual first split, a contradiction.
This counts levels, not all predecessors on the path.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

variable {H : Set Tag} {D : Path} {A : Set (Set ℕ)} {X : Set ℕ} {σ : Scheme}

theorem leaves_slice {u : ℕ → SIndex} (m : StrictMono u) {n : ℕ} {a : Set ℕ}
    (h : Leaves H D (u n) a) : AlmostSubset a (slice H D u n) := by
  have q : (⋃ j < n, a ∩ exit H D (u j)).Finite :=
    (finite_Iio n).biUnion fun j l => h.2 _ (m (show j < n from l))
  apply (h.1.union q).subset
  intro x e
  apply or_iff_not_imp_left.mpr
  intro k
  have w : x ∈ exit H D (u n) := not_not.mp fun l => k ⟨e.1,l⟩
  have r : x ∈ ⋃ j < n, exit H D (u j) := not_not.mp fun d => e.2 ⟨w,d⟩
  obtain ⟨j,l,p⟩ := mem_iUnion₂.mp r
  exact mem_iUnion₂.mpr ⟨j,l,e.1,p⟩

def crossings (H : Set Tag) (A : Set (Set ℕ)) (X : Set ℕ) (D : Path) (i : SIndex) :=
  {j | j < i ∧ ∃ a ∈ traces A X, Leaves H D j a}

theorem exit_rich {u : ℕ → SIndex} (m : StrictMono u) {i : SIndex}
    (p : (range u ∩ crossings H A X D i).Infinite) : Rich (slice H D u) A X := by
  intro w
  apply p
  apply (w.image u).subset
  rintro _ ⟨⟨n,rfl⟩,_,a,⟨ha,l⟩,h⟩
  exact ⟨n,⟨a,ha,leaves_slice m h,l⟩,rfl⟩

theorem crossing_bound (v : Sound σ A H) (hx : ¬ InIdeal A X) :
    #(crossings H A X (address σ H A X) (stop σ H v.ad hx)) < boundingNumber := by
  by_contra! h
  obtain ⟨i,r,w,e⟩ := σ.meet.capture_late σ.P _ h
  obtain ⟨a,d⟩ := splits σ.unb (separate_slice _ _ _) v.ad (exit_rich r.1 e)
  obtain ⟨j,m,l⟩ := w (some a)
  have hit : PosSplit A X (cut σ H (address σ H A X) (σ.P.seat (i,some a))) := by
    rwa [cut_test _ _ _ r]
  exact (l.trans m.1).not_ge (wellFounded_lt.min_le
    (s := {j | PosSplit A X (cut σ H (address σ H A X) j)})
    (x := σ.P.seat (i,some a)) hit)

theorem traces_bound {B : Set (Set ℕ)} (hc : B.Countable)
    (cover : A ⊆ B ∪ Tag.carrier '' H) (v : Sound σ A H) (hx : ¬ InIdeal A X)
    (fresh : FreshAt H (address σ H A X) (stop σ H v.ad hx)) :
    #(traces A X) < boundingNumber := by
  let D := address σ H A X
  let I := crossings H A X D (stop σ H v.ad hx)
  let C := fun i : I => traces A (X ∩ exit H D i.val)
  have small (i : I) : (C i).Finite := ideal_traces_finite v.ad (exit_small v hx i.property.1)
  have bound := union_bound (le_max_left ℵ₀ (#I)) (le_max_right ℵ₀ (#I)) C
    (fun i => (le_aleph0_iff_set_countable.mpr (small i).countable).trans (le_max_left _ _))
  have codes (j) (_ : j < stop σ H v.ad hx) : D j = cut σ H D j ∨ D j = (cut σ H D j)ᶜ :=
    by
      change address σ H A X j = _ ∨ address σ H A X j = _
      rw [address_at σ H A X j]
      exact pick_cases _ _ _
  have sub : traces A X ⊆ B ∪ ⋃ i, C i := by
    rintro a ⟨m,l⟩
    rcases cover m with h | ⟨t,h,rfl⟩
    · exact Or.inl h
    obtain ⟨j,d,w⟩ := first_exit v fresh codes h
    have r : j ∈ I := ⟨d,t.carrier,⟨m,l⟩,w⟩
    refine Or.inr (mem_iUnion.mpr ⟨⟨j,r⟩,m,(l.diff w.1).mono ?_⟩)
    rintro x ⟨⟨p,q⟩,u⟩
    exact ⟨⟨p,not_not.mp fun z => u ⟨q,z⟩⟩,q⟩
  exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le
      ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_boundingNumber)
      (bound.trans_lt (max_lt aleph0_lt_boundingNumber (crossing_bound v hx))))

theorem scheduled_escape {B : Set (Set ℕ)} (hc : B.Countable)
    (cover : A ⊆ B ∪ Tag.carrier '' H) (v : Sound σ A H) (small : #H < 𝔠)
    (hx : ¬ InIdeal A X) :
    ∃ t : Tag, t.carrier ⊆ X ∧ t.carrier.Infinite ∧ t.carrier ∈ Orthogonal A ∧
      Follows σ H t ∧ FreshAt H t.path t.stop := by
  obtain ⟨Y,y,h,w⟩ := fresh_address σ v.ad small hx
  obtain ⟨a,s,m,o⟩ := escape_of_small_traces v.ad h
    ((traces_bound hc cover v h w).trans_le boundingNumber_le_almostDisjointnessNumber)
  exact ⟨⟨a,stop σ H v.ad h,address σ H A Y⟩,s.trans y,m,o,
    tag_follows σ v.ad H h s o,w⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate

import InfinitaryCombinatorics.PCF.SignedTailCells

/-!
# A union of disjoint actual inner tails with eventual signs towards the top
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

structure SignedTailLeaves (T X : Set (Point δ)) (i : Point δ)
    (P : ℕ × ℕ → Point δ → Prop) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (z : ℕ × ℕ → Prop) (Y : Set (Point δ)) : Prop where
  pool : Y ⊆ X
  leaves : ∀ l ∈ Y, ∃ s, l ∈ range (x (e s)) ∧ l < e s ∧ q l = e s ∧
    l ∉ range e ∧ (∀ m < s, e m < l) ∧ e s ∈ T
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually Y
  signs : ∀ t, ∃ j < i, ∀ l ∈ Y, j < l → (P t l ↔ z t)

theorem DoubleRowSource.trim (w : DoubleRowSource k T X i P e x q L b c z) :
    ∃ Y, SignedTailLeaves T X i P e x q z Y := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat (ℕ × ℕ)
  let V (m : ℕ) (l) := P (g m) l ↔ z (g m)
  let Y := ⋃ s, signedCell e x q V s
  have ht (l) (hl : l ∈ Y) := mem_iUnion.mp hl
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨s,hs⟩ := ht l hl
    obtain ⟨m,rfl⟩ := hs.1
    exact ((w.inner _ (mem_range_self s)).sites m).1
  · intro l hl
    obtain ⟨s,hs⟩ := ht l hl
    exact ⟨s,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,(w.outer s).1⟩
  · rintro _ ⟨s,rfl⟩
    exact (innerCutLaw x _).eventually_mono (w.signed_cell V s)
      fun l hl => mem_iUnion.mpr ⟨s,hl⟩
  intro t
  obtain ⟨m,rfl⟩ := hg t
  have hfin : {s | ¬ (innerCutLaw x (e s)).Eventually (V m)}.Finite :=
    (Ideal.finiteSet_small_iff _).mp (w.sign (g m))
  obtain ⟨d,hd⟩ := hfin.bddAbove
  refine ⟨e (max m d),(w.outer _).2,fun l hl hlt => ?_⟩
  obtain ⟨s,hs⟩ := ht l hl
  have hms := w.increasing.lt_iff_lt.mp (hlt.trans hs.2.1)
  have hw : (innerCutLaw x (e s)).Eventually (V m) :=
    Classical.byContradiction fun hno => ((le_max_right _ _).trans_lt hms).not_ge (hd hno)
  exact hs.2.2.2.2.2 _ ((le_max_left _ _).trans_lt hms) hw

end InfinitaryCombinatorics.PCF

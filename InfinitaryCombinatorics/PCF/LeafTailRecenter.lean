import InfinitaryCombinatorics.PCF.FloorComparison

/-!
# An owner ceiling for countably many genuine eventual tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- A common cutoff on each entire inner tail. Its escape property
concerns the ordinary order tail at i, not merely the sum ideal. -/
structure LeafCeiling (Y Z : Set (Point δ)) (i : Point δ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (V : ℕ → Point δ → Prop) : Prop where
  sub : Z ⊆ Y
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually Z
  grow : ∀ n, ∃ j < i, ∀ l ∈ Z, j < l → n < h (q l)
  test : ∀ l ∈ Z, 0 < h (q l) → V (h (q l)) l

theorem SharedCutWitness.owner_ceiling (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (V : ℕ → Point δ → Prop)
    (he : ∀ n, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (V n)) :
    ∃ h : Point δ → ℕ,
      (∀ j, 0 < h j → (innerCutLaw x j).Eventually (V (h j))) ∧
      ∀ n, ∃ t < i, ∀ l ∈ Y, t < l → n < h (q l) := by
  classical
  let u := Function.invFun e
  have hu : Function.LeftInverse u e := Function.leftInverse_invFun w.source.increasing.injective
  let D (j : Point δ) (n : ℕ) := (innerCutLaw x j).Eventually (V n)
  let H' (j : Point δ) := Nat.findGreatest (D j) (u j)
  refine ⟨H',fun j hj => Nat.findGreatest_of_ne_zero rfl hj.ne',?_⟩
  intro n
  have hfin : {s | ¬ D (e s) (n+1)}.Finite := (Ideal.finiteSet_small_iff _).mp (he _)
  obtain ⟨t,ht⟩ := hfin.bddAbove
  refine ⟨e (max t n),(w.source.outer _).2,fun l hl hlt => ?_⟩
  obtain ⟨s,_,hs,hq,_⟩ := w.trimmed.leaves l hl
  have hms := w.source.increasing.lt_iff_lt.mp (hlt.trans hs)
  have hs' := (le_max_left _ _).trans_lt hms
  have hn : n < s := (le_max_right _ _).trans_lt hms
  have hd : D (e s) (n+1) := Classical.byContradiction fun hno => hs'.not_ge (ht hno)
  rw [hq]
  exact Nat.le_findGreatest (show n+1 ≤ u (e s) by rw [hu s]; exact hn) hd

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.FrozenCutLaw

/-!
# Low terminal and high relayed values from one and the same outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- The two readings keep the actual outer law. The joined reading
uses the original relay table and the original terminal factors. -/
structure TerminalLawPair (k b : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q : Set (Point δ)) (i : Point δ)
    (V : Point δ → Ideal (Point δ)) (U : Ideal (Point δ)) : Prop where
  pure : ∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (horizontalRow k n i))
  peak : HasTrueCofinality (frame b U) (length (b i))
  law : CutLaw Q i (U.fubini V)
  lifted : HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length (b i))
  present : U.Eventually fun j => (j,0) ∈ G (horizontalRow k 0 i)
  absent : (U.fubini V).Eventually fun j => (j,0) ∉ G (horizontalRow k 0 i)

theorem FrozenTrace.pair (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (q : RecurrentPrefixTower k μ G E Q T V b) (hq : Q ⊆ E)
    (hm : horizontalRow k 0 i < b i) (ht : S ⊆ T) (hs : S ⊆ cutSlice C i D)
    (hU : CutLaw S i U) : TerminalLawPair k b G Q i V U := by
  have hv := q.tail h.aleph h.size h.system hq ht hU
  have hw := q.table.join (hU.enlarge (ht.trans q.active))
  have hb := fubini_tcf (a := horizontalRow k 0) (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j))
    V q.table.ultra q.table.value hU.ultra hv
  refine ⟨p.canonical h (hU.enlarge hs),hv,hw,hb,
    U.eventually_mono hU.sites (fun j hj => p.read j (hs hj.1) 0),?_⟩
  exact (hw.ultra.eventually_or_eventually_not _).resolve_left fun he =>
    hm.not_ge (terminal_le_of_mem h.aleph h.size h.system hw.ultra hb he)

end InfinitaryCombinatorics.PCF

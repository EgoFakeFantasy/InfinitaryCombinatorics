import InfinitaryCombinatorics.PCF.GapAddressSites

/-!
# One outer law, the prescribed shift and the prescribed Fubini join
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
structure GapTerminalReadings (k b : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q S : Set (Point δ))
    (g : Point δ → Point δ) (i : Point δ) (V : Point δ → Ideal (Point δ))
    (U : Ideal (Point δ)) : Prop extends TerminalLawPair k b G Q i V U where
  pushed : CutLaw (g '' S) i (U.pushforward g)
  same : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length (b i))
  outside : (U.pushforward g).Eventually fun j => (j,0) ∉ G (horizontalRow k 0 i)

theorem GapAddresses.readings (p : GapAddresses k b T S g)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (hq : Q ⊆ E) (hi : i ∈ T) (hm : b i ∉ range (horizontalRow k 0))
    (f : FrozenTrace k G C i D) (hU : CutLaw (S ∩ cutSlice C i D) i U) :
    GapTerminalReadings k b G Q S g i V U := by
  have hp := p.push hi (hU.enlarge inter_subset_left)
  have ht := p.toTowerAddresses.terminal q h.aleph h.size h.system hq hp
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hh : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i hi hm)
  refine ⟨f.pair h q hq hh (inter_subset_left.trans p.sub) inter_subset_right hU,hp,ht,?_⟩
  exact (hp.ultra.eventually_or_eventually_not _).resolve_left fun he =>
    hh.not_ge (terminal_le_of_mem h.aleph h.size h.system hp.ultra ht he)

end InfinitaryCombinatorics.PCF

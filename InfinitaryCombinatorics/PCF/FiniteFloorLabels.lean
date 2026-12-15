import InfinitaryCombinatorics.PCF.FloorCompact

/-!
# Order the finite covers by genuine terminal generator membership
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem FloorCover.refine (h : FloorCover k B C i τ Y)
    (h' : FloorCover k B X i τ A)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hs : C ⊆ X) (hj : j ∈ Y) :
    ∃ t ∈ A, TerminalTest k B t j := by
  obtain ⟨W,hW,hw⟩ := (h.label _ hj).2
  obtain ⟨s,hsl,hsev⟩ := h'.covers _ (hW.enlarge hs)
  refine ⟨s,hsl,?_⟩
  unfold TerminalTest
  rw [← hB.closed _]
  change OnSupport (rowArray k) (B _) (rowArray k (j,0))
  let r (x : Point δ) := (x,(0 : ℕ))
  have hf (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  have hu := hW.ultra.pushforward r
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hsev,
    (readout_tcf_iff r (rowArray_regular hk) hf hW.ultra _).mpr hw⟩

theorem DominantTrace.on_cut (h : DominantTrace k μ B E R) (hr : R ⊆ E)
    (ht : PrefixTop k E i τ) (hlt : τ < μ)
    (ha : AtTail (horizontalRow k 0) R i ν) :
    ν ≤ τ ∧ (ν < τ → ν ∈ range (horizontalRow k 0)) := by
  obtain ⟨W,hW,hw⟩ := ha
  refine ⟨ht.2 _ ((hW.enlarge hr).on_prefix hw),fun hν => ?_⟩
  by_contra hn
  have hd : TerminalDefect k μ W ν := ⟨hν.trans hlt,hn,hw⟩
  exact hν.ne ((h _ _ _ hW hd).2.1.unique ht)

theorem DominantTrace.floors (h : DominantTrace k μ B E R)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hi : ∃ j, j < i)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ) (hlt : τ < μ)
    (hn : ¬ OnOneFloor k B R i τ) :
    ∃ F : ℕ → Set (Point δ), ∀ d, FloorCover k B (terminalFloor k B R d) i τ (F d) := by
  apply Classical.axiomOfChoice
  intro d
  apply compact_terminal_cover hk hp hB hi
  intro ν hv
  have hh := h.on_cut hr ht hlt (hv.mono inter_subset_left)
  have hne : ν ≠ τ := by
    intro he
    exact hn ⟨d,he ▸ hv⟩
  exact ⟨lt_of_le_of_ne hh.1 hne,hh.2 (lt_of_le_of_ne hh.1 hne)⟩

end InfinitaryCombinatorics.PCF

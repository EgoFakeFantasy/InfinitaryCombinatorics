import InfinitaryCombinatorics.PCF.RisingPanelRecursion

/-!
# A single cofinal thinning supporting all the selected true traces
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν γ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j : Point δ} {C E T R D : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {n d N : ℕ}
  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {s : Point δ → ULift.{u} ℕ → Cardinal.{u}}
  {F : Set Cardinal.{u}} {Z Y : Set ℕ} {L : Ideal (ULift.{u} ℕ)}
  {K : Ideal (Point δ × ℕ)}
  {A X : Set (Point δ)} {W : Ideal (Point δ)} {a : ULift.{u} ℕ → Cardinal.{u}}
  {x : ℕ → Point δ} {z : ℕ → Set ℕ} {q : ℕ → Cardinal.{u}}
theorem diagonal_height_set (ha : Antitone z)
    (hz : ∀ n, z n ⊆ Y ∧ IsCofinal (z n)) :
    ∃ W ⊆ Y, IsCofinal W ∧ ∀ n, ∃ d, ∀ m ≥ d, m ∈ W → m ∈ z n := by
  choose g hg hg' using fun n => (hz n).2 n
  refine ⟨range g,?_,fun n => ⟨g n,mem_range_self _,hg' n⟩,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (hz n).1 (hg n)
  intro n
  obtain ⟨a,ha'⟩ := ((Set.finite_lt_nat n).image g).bddAbove
  refine ⟨a+1,?_⟩
  rintro _ hm ⟨t,rfl⟩
  have hnt : n ≤ t := le_of_not_gt fun hlt =>
    (Nat.not_succ_le_self a) (hm.trans (ha' ⟨t,hlt,rfl⟩))
  exact ha hnt (hg t)

theorem ExactPanel.common_lows (h : ExactPanel k μ B R i U τ V b) (hs : PureProfile k V s)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hl : PersistentLows s U τ Z)
    (hP : ∀ n, U.Eventually (P n))
    (hy : Y ⊆ Z) (hc : IsCofinal Y) :
    ∃ X ⊆ Y, IsCofinal X ∧ ∃ x q, MarkedGrowth k T i τ P x q ∧
      ∀ n, SpectralTrace (s (x n)) (heightFr X) (q n) (q n) := by
  obtain ⟨x,q,z,hm,ha,hz⟩ := h.rising_sequence hs hk hp hw hB hU ht hl hP hy hc
  obtain ⟨X,hx,hc',hX⟩ := diagonal_height_set ha (fun n => ⟨(hz n).1,(hz n).2.1⟩)
  refine ⟨X,hx,hc',x,q,hm,?_⟩
  have hV (j) := (h.law j).ultra
  intro n
  exact heightTrace_of_unique (hs.regular hk hV (x n))
    (hs.countable_lt hk (hV (x n))) hc'
    (fun _ h' => (h'.lift (hX n)).eq_of_trace (hz n).2.2)

end InfinitaryCombinatorics.PCF

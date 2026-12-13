import InfinitaryCombinatorics.Invariants.Classical

/-! Two applications of the alternating interval construction. -/
namespace InfinitaryCombinatorics.Formalizations.Classics
open Set Cardinal Invariants

def cut (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (cut g n) (g (cut g n)) + 1

theorem cut_mono (g : ℕ → ℕ) : StrictMono (cut g) :=
  strictMono_nat_of_lt_succ fun n => by rw [cut]; exact Nat.lt_succ_of_le (le_max_left _ _)

def alternate (g : ℕ → ℕ) : Set ℕ :=
  {x | ∃ n, cut g (2*n) ≤ x ∧ x < cut g (2*n+1)}

theorem infinite_of_tail {s : Set ℕ} (h : ∀ n, ∃ x ∈ s, n ≤ x) : s.Infinite := by
  intro hf
  obtain ⟨n, hn⟩ := hf.bddAbove
  obtain ⟨x, hx, he⟩ := h (n+1)
  exact Nat.not_succ_le_self n (he.trans (hn hx))

/-- Once the next point function is dominated, every sufficiently late
interval meets the set, independently of the parity of its index. -/
theorem alternate_splits {s : Set ℕ} {f g : ℕ → ℕ}
    (hf : ∀ n, f n ∈ s ∧ n ≤ f n) (hg : EventuallyLE f g) :
    R0.Splits (alternate g) s := by
  obtain ⟨N, hN⟩ := hg
  have hit (m k : ℕ) (h : N ≤ k) (hm : m ≤ k) :
      ∃ x ∈ s, m ≤ x ∧ cut g k ≤ x ∧ x < cut g (k+1) := by
    have hk := (cut_mono g).id_le k
    refine ⟨_, (hf _).1, (hm.trans hk).trans (hf _).2, (hf _).2, ?_⟩
    rw [cut]
    exact Nat.lt_succ_of_le ((hN _ (h.trans hk)).trans (le_max_right _ _))
  constructor
  · apply infinite_of_tail
    intro m
    obtain ⟨x,hx,hm,hl,hr⟩ := hit m (2*(N+m)) (by omega) (by omega)
    exact ⟨x, ⟨hx, N+m, hl, hr⟩, hm⟩
  · apply infinite_of_tail
    intro m
    obtain ⟨x,hx,hm,hl,hr⟩ := hit m (2*(N+m)+1) (by omega) (by omega)
    refine ⟨x, ⟨hx, ?_⟩, hm⟩
    rintro ⟨k, h1, h2⟩
    have h3 := (cut_mono g).lt_iff_lt.mp (hl.trans_lt h2)
    have h4 := (cut_mono g).lt_iff_lt.mp (h1.trans_lt hr)
    omega

theorem bounding_le_reaping : boundingNumber ≤ reapingNumber := by
  obtain ⟨A, hA, he⟩ := exists_minimum_unreaped
  rw [← he]
  by_contra! h
  choose f hf using fun a : A => infinite_tail_point (hA.1 a a.property)
  obtain ⟨g, hg⟩ := bounding_of_card_lt h f
  obtain ⟨s, hs, hn⟩ := hA.2 (alternate g)
  exact hn (alternate_splits (hf ⟨s,hs⟩) (hg ⟨s,hs⟩))

theorem omegaSplitting_le_dominating : omegaSplittingNumber ≤ dominatingNumber := by
  obtain ⟨D,hd,he⟩ := exists_minimum_dominating
  let S := alternate '' D
  have hS : OmegaSplitting S := by
    intro A hA
    choose f hf using fun n => infinite_tail_point (hA n)
    obtain ⟨g, hg⟩ := countable_functions_bounded (countable_range f)
    obtain ⟨d, hD, h⟩ := hd g
    exact ⟨_, mem_image_of_mem alternate hD,
      fun n => alternate_splits (hf n) ((hg _ (mem_range_self n)).trans h)⟩
  exact (show omegaSplittingNumber ≤ #S from csInf_le' ⟨S,hS,rfl⟩).trans
    ((mk_image_le).trans he.le)

theorem splitting_le_dominating : R0.splittingNumber ≤ dominatingNumber :=
  splittingNumber_le_omegaSplittingNumber.trans omegaSplitting_le_dominating

end InfinitaryCombinatorics.Formalizations.Classics

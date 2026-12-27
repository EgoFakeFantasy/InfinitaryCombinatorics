import Formalizations.MeetingMAD.Square
import Formalizations.MeetingMAD.Cone

namespace Formalizations.MeetingMADArithmetic

open Set
open Formalizations.MeetingMAD

universe u v
variable {α : Type u} {P : Type v} [Preorder P]

/-- Cone escape permits restricting to a stronger cone and only assumes genuine
countable-chain upper bounds; no claim of pairwise compatibility is made.
It is not being identified with the internally directed receiver. -/
theorem cone_escape_of_no_survival {D : Bank α} {r : ℕ → Set α → ℕ}
    (hr : ∀ n, Monotone (r n)) (hc : ChainUpper P) (φ : P → Bank α)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b)) (p : P)
    (hs : ∀ q, p ≤ q → Small r (φ q))
    (hn : ∀ c, ¬EmptySurvives D r c) :
    ∃ q, p ≤ q ∧ ∃ R, Admissible D R ∧ Positive r R ∧
      ∀ u, q ≤ u → TailDisjoint R (φ u) := by
  classical
  by_contra! h
  let Q := {q : P // p ≤ q}
  have hQ : ChainUpper Q := by
    intro a ha
    obtain ⟨u,hu⟩ := hc (fun i => (a i).val) (fun i j hij => ha hij)
    exact ⟨⟨u,le_trans (a 0).property (hu 0)⟩,hu⟩
  let ψ : Q → Bank α := fun q => φ q.val
  have hhit : DenseHit D r ψ := by
    intro q R hR hP
    obtain ⟨u,hqu,hbad⟩ := h q.val q.property R hR hP
    exact ⟨⟨u,le_trans q.property hqu⟩,hqu,hbad⟩
  obtain ⟨c,hc'⟩ := survives_of_denseHit hr hQ ψ (fun a b h => hm a.val b.val h)
    ⟨p,le_rfl⟩ (fun q _ => hs q.val q.property) hhit
  exact hn c hc'

/-- Exact square-rank discretization, used only to obtain one uniformly
bounded stronger cone. -/
noncomputable def squareRank (n : ℕ) (A : Set BoxTuple) : ℕ := by
  classical
  exact ((Finset.range (n+1)).filter (fun k => HasSquare n k A)).sup id

theorem squareRank_mono (n : ℕ) : Monotone (squareRank n) := by
  classical
  intro A B hab
  unfold squareRank
  apply Finset.sup_mono
  intro k hk
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2.mono hab⟩

theorem squareRank_bound {n K : ℕ} {A : Set BoxTuple} :
    squareRank n A ≤ K ↔ ∀ k > K, ¬HasSquare n k A := by
  classical
  constructor
  · intro h k hk hsq
    have hle : k ≤ squareRank n A := by
      unfold squareRank
      apply Finset.le_sup (f := id)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsq.1; omega),hsq⟩
    omega
  · intro h
    unfold squareRank
    apply Finset.sup_le
    intro k hk
    have hsq := (Finset.mem_filter.mp hk).2
    by_contra! hh
    exact h k hh hsq

theorem squareTailBound_iff {A : Bank BoxTuple} {K : ℕ} :
    TailBound squareRank A K ↔ SquareCap A K := by
  constructor
  · rintro ⟨N,hN⟩
    exact ⟨N,fun n hn => squareRank_bound.mp (hN n hn)⟩
  · rintro ⟨N,hN⟩
    exact ⟨N,fun n hn => squareRank_bound.mpr (hN n hn)⟩

theorem squareSmall_iff {A : Bank BoxTuple} : Small squareRank A ↔ SquareSmall A :=
  exists_congr (fun _ => squareTailBound_iff)

theorem square_cone_uniform_cap (hc : ChainUpper P) (φ : P → Bank BoxTuple)
    (hm : ∀ a b, a ≤ b → TailSubset (φ a) (φ b)) (p : P)
    (hs : ∀ q, p ≤ q → SquareSmall (φ q)) :
    ∃ q, p ≤ q ∧ ∃ K, ∀ u, q ≤ u → SquareCap (φ u) K := by
  obtain ⟨q,hq,K,hK⟩ := cone_uniform_bound squareRank_mono hc φ hm p
    (fun u hu => squareSmall_iff.mpr (hs u hu))
  exact ⟨q,hq,K,fun u hu => squareTailBound_iff.mp (hK u hu)⟩

end Formalizations.MeetingMADArithmetic


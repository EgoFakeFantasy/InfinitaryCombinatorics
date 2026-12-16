import InfinitaryCombinatorics.PCF.SharedLeafLaws

/-!
# A single leaf set retains the original law while testing every tail law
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

structure SharedCutWitness (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E T X Y : Set (Point δ))
    (i : Point δ) (a R : ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (L : ℕ → Point δ → Cardinal.{u}) (b c : ℕ → Cardinal.{u}) (z : ℕ × ℕ → Prop) :
    Prop where
  source : DoubleRowSource k T X i (firstHatTest k G i) e x q L b c z
  pool : X ⊆ E
  countable : X.Countable
  top : ∀ U, CutLaw X i U → ∃ τ, FullRowsOn k U i a τ
  trimmed : SignedTailLeaves T X i (firstHatTest k G i) e x q z Y
  omitted : OmitsFirstBlock k Y i R
  singular : ∀ l ∈ Y, (k l).IsSingular

theorem SharedCutWitness.below (w : SharedCutWitness k G E T X Y i a R e x q L b c z) :
    ∀ l ∈ Y, l < i := by
  intro l hl
  obtain ⟨s,_,hs,_⟩ := w.trimmed.leaves l hl
  exact hs.trans (w.source.outer s).2

theorem SharedCutWitness.retained (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    J.Eventually Y ∧ ∀ l < i, J.Eventually fun j => l < j := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have hs : D.Eventually (range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall mem_range_self
  refine ⟨hl _ (D.eventually_mono hs w.trimmed.retain), fun l h => hl _ ?_⟩
  exact D.eventually_mono (D.eventually_and hs (w.source.cofinal _ h))
    fun j hj => (w.source.inner _ hj.1).finalSeg _ hj.2

theorem SharedCutWitness.high (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : J.IsProper)
    (hl : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le J) :
    FullRowsOn k J i a (c 0) := by
  have p := w.source.products ha
  exact all_tail_to_frechet (c := c) w.top ha hp
    (fun _ hu he => w.source.leaf_tail hu (fun _ h => he _ (hl _ h)))
    (fun n => horizontalRow_extension ha p.proper hp hl (p.flat n))

end InfinitaryCombinatorics.PCF

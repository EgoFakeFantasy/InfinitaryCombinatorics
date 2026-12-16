import InfinitaryCombinatorics.PCF.ClosedGapOwners

/-!
# One Fréchet thinning synchronizes the entire true table and preserves the old owners
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}
  {L : ℕ → Point δ → Cardinal.{u}} {g : ℕ → Point δ → Point δ}
  {T : Set (Point δ)} {e f : ℕ → Point δ}
  {n a R : ℕ} {c b z : ℕ → Cardinal.{u}} {t : Point δ}

/-- A second Fréchet law on the owners reads all actual inner
lengths. On the right gaps the sum reads those same values
at the original heights. -/
structure RelayProducts (k : Point δ → Cardinal.{u})
    (V : Point δ → Ideal (Point δ)) (L : ℕ → Point δ → Cardinal.{u})
    (e f : ℕ → Point δ) (z : ℕ → Cardinal.{u}) : Prop where
  strict : StrictMono f
  sites : ∀ m, f m ∈ range e
  refinement : ((Ideal.finiteSet ℕ).pushforward e).Le ((Ideal.finiteSet ℕ).pushforward f)
  proper : (((Ideal.finiteSet ℕ).pushforward f).fubini V).IsProper
  inner : ∀ n, HasTrueCofinality
    (frame (L n) ((Ideal.finiteSet ℕ).pushforward f)) (length (z n))
  raw : ∀ n, HasTrueCofinality
    (frame (horizontalRow k n) (((Ideal.finiteSet ℕ).pushforward f).fubini V))
    (length (z n))

theorem GapReadings.products (p : GapReadings k μ G E y V L)
    (w : OrderedGap k μ G C E d y q V) (ha : ∀ j, ℵ₀ ≤ k j)
    (he : StrictMono e) (hs : ∀ m, e m ∈ E) :
    ∃ f z, RelayProducts k V L e f z := by
  obtain ⟨f,z,hf,hsite,hl,ht⟩ := thin_return_ladder he (A := L)
    (fun n j => (p.size n j).1) (fun n j => (p.size n j).2)
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hh : ((Ideal.finiteSet ℕ).pushforward f).Eventually E :=
    hl _ ((Ideal.finiteSet ℕ).eventually_of_forall hs)
  have hq := w.split hj hh
  refine ⟨f,z,hf,hsite,hl,hq.proper_flat,ht,?_⟩
  intro n
  have hr (j) := (p.size n j).1
  have hr' (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  obtain ⟨Φ,hΦ⟩ := hq.order hr hr' (fun j _ => p.value n j)
  exact (hΦ.tcf hj hq.proper_flat hr hr').mp (ht n)

end InfinitaryCombinatorics.PCF

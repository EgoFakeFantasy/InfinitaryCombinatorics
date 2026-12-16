import InfinitaryCombinatorics.PCF.RelayProducts

/-!
# Recover the actual triple generator chain for every sub-ambient positive reading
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

theorem RelayProducts.inner_test (p : RelayProducts k V L e f z)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (n : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      (V j).Eventually fun l => (l,n) ∈ G (z n) := by
  have hi (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hp x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hh := ((hG.readout_iff (rowArray_regular ha) (rowArray_progressive ha hp)
    hi p.proper (fun l => (l,n))).mp (p.raw n)).1
  exact (Ideal.fubini_eventually_iff _ _ _).mp hh

/-- Below μ, on all but finitely many owners the middle address
is genuine, captures the old one, and belongs to the generator
for the actual sum. -/
theorem RelayProducts.chain (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L)
    (hg : RelayAddresses k μ G E y L g) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hz : z (n+1) < μ) :
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j)) ∧
      (g n j,n+1) ∈ G (z (n+1)) := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hE : J.Eventually E := p.refinement _ ((Ideal.finiteSet ℕ).eventually_of_forall he)
  apply J.eventually_mono (J.eventually_and hE (p.inner_test ha hp hG (n+1)))
  intro j hj
  have hv := w.ultra j
  have hl : L (n+1) j ≤ z (n+1) :=
    pairedRow_le_of_generator (h := fun _ => n) ha hp hG hv (hL.value (n+1) j) hj.2
  obtain ⟨hval,hh⟩ := hg.exact_at _ _ hj.1 (hl.trans_lt hz)
  refine ⟨hval,hh,?_⟩
  rw [← hG.closed _]
  change OnSupport (rowArray k) (G (z (n+1))) (horizontalRow k (n+1) (g n j))
  rw [hval]
  let a (l : Point δ) := (l,n+1)
  have hf (x : Point δ × ℕ) : #(Point δ) < rowArray k x :=
    (hp x.1).trans (base_lt_horizontalRow k x.2 x.1)
  have hu := hv.pushforward a
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn hj.2,
    (readout_tcf_iff a (rowArray_regular ha) hf hv _).mpr (hL.value (n+1) j)⟩

end InfinitaryCombinatorics.PCF

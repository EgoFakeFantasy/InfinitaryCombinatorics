import InfinitaryCombinatorics.PCF.InterleavedReadings

/-!
# Same-cut comparison with all owner rows, plus exact displaced addresses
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

theorem RelayProducts.monotone (p : RelayProducts k V L e f z)
    (w : OrderedGap k μ G C E d y q V) (he : ∀ m, e m ∈ E)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G)
    (ht : HasTrueCofinality (frame (horizontalRow k n)
      ((Ideal.finiteSet ℕ).pushforward e)) (length ν)) :
    min ν μ ≤ z n := by
  let J := (Ideal.finiteSet ℕ).pushforward f
  have hj := Ideal.finiteSet_isProper.pushforward f
  have hE : J.Eventually E := p.refinement _ ((Ideal.finiteSet ℕ).eventually_of_forall he)
  have hx := horizontalRow_extension ha (Ideal.finiteSet_isProper.pushforward e)
    hj p.refinement ht
  exact (w.ordered (r := fun _ => n) ha hp hw hG hj hE p.proper
    (fun _ h => h) hx).2.1 _ (p.raw n)

/-- Output at one original first-gap site. The table z is indexed
by the actual heights, not by the shortened late-row enumeration. -/
structure InterleavedReturn (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (T : Set (Point δ)) (i t : Point δ)
    (a R : ℕ) (V : Point δ → Ideal (Point δ)) (L : ℕ → Point δ → Cardinal.{u})
    (y : Point δ → Point δ) (g : ℕ → Point δ → Point δ)
    (e f : ℕ → Point δ) (c b z : ℕ → Cardinal.{u}) : Prop where
  start : SimultaneousFirstBlock k μ T i t a R e c b
  relay : RelayProducts k V L e f z
  owner : min (c 0) μ ≤ z 0
  positive : ∀ n, min (b n) μ ≤ z (n+1)
  late : ∀ n, finStep (k t) (a+n+1) ≤ z (a+n+1)
  terminal : horizontalRow k 0 t ≤ z 0
  between : ∀ n m, f m < y (f m) ∧ y (f m) ≤ g n (f m) ∧ g n (f m) < f (m+1)
  displaced : ∀ n, z (n+1) < μ →
    HasTrueCofinality (frame (horizontalRow k (n+1))
      ((Ideal.finiteSet ℕ).pushforward (g n ∘ f))) (length (z (n+1))) ∧
    ((Ideal.finiteSet ℕ).pushforward f).Eventually fun j =>
      horizontalRow k (n+1) (g n j) = L (n+1) j ∧
      (j,n+1) ∈ G (horizontalRow k (n+1) (g n j)) ∧
      (g n j,n+1) ∈ G (z (n+1))

theorem SimultaneousFirstBlock.relay (p : SimultaneousFirstBlock k μ T i t a R e c b)
    (w : OrderedGap k μ G C E d y q V)
    (hL : GapReadings k μ G E y V L) (hg : RelayAddresses k μ G E y L g)
    (he : T ⊆ E) (hcl : ∀ l ∈ T, ∀ j < l, ∀ n, g n j < l)
    (ha : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hμ : horizontalRow k 0 t < μ) :
    ∃ f z, InterleavedReturn k μ G T i t a R V L y g e f c b z := by
  have hE (m) := he (p.sites m).1
  obtain ⟨f,z,u⟩ := hL.products w ha p.increasing hE
  have hh := u.monotone (n := 0) (ν := c 0) w hE ha hp hw hG (p.actual 0)
  have hpos (n : ℕ) := u.monotone (n := n+1) (ν := b n) w hE ha hp hw hG
    (p.screen.actual n)
  have hs (m) : f m ∈ T := by
    obtain ⟨a,ha'⟩ := u.sites m
    exact ha' ▸ (p.sites a).1
  refine ⟨f,z,p,u,hh,hpos,?_,(le_min p.large hμ.le).trans hh,
    hg.interleave w hcl u.strict hs,?_⟩
  · intro n
    apply le_trans _ (hpos (a+n))
    rw [p.late_eq n]
    exact le_min (p.lower n)
      ((finStep_lt_omegaStep (k t) (a+n+1)).trans ((Order.lt_succ _).trans hμ)).le
  exact fun _ h => ⟨u.interleaved w hL hg hE ha hp hG h,u.chain w hL hg hE ha hp hG h⟩

end InfinitaryCombinatorics.PCF

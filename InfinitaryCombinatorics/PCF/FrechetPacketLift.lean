import InfinitaryCombinatorics.PCF.HorizontalLadder

/-!
# Strict graph interpolation on a synchronized ladder

Its Fréchet trace supplies the terminal ultrafilter needed for
interpolation. The resulting graph ultrafilter still extends that
same trace, so it respects *every* horizontal spectral interval.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ τ ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {E : Set (Point δ)} {e : ℕ → Point δ} {b : ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {F : ℕ → Set (Point δ)} {p : Point δ → ℕ → Point δ}

/-- The bounds for the fixed rows and the exact value for the
moving rows hold simultaneously over the same choice of D. -/
theorem FinitePacketMap.synchronized_graph (h : FinitePacketMap k E τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #(Point δ) < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (ht : τ < μ) (hn : τ ∉ range (horizontalRow k 0))
    (hb : b 0 = τ) (hi : StrictMono e) (hE : ∀ m, e m ∈ E)
    (hs : ∀ n, SpectralTrace (horizontalRow k n) ((Ideal.finiteSet ℕ).pushforward e)
      (horizontalFloor μ ρ (b n)) (b n))
    (L : ℕ → Set ℕ) (hl : ∀ m, IsCofinal (L m)) :
    ∃ (g : ℕ → ℕ) (D : Ideal ℕ), StrictMono g ∧ (∀ n, g n ∈ L n) ∧
      D.IsUltrafilterDual ∧ (Ideal.finiteSet ℕ).Le D ∧
      SinglePacketGraph k F p (D.pushforward e) (L ∘ Function.invFun e) τ
        (g ∘ Function.invFun e) ∧
      ∀ n ν, HasTrueCofinality (frame (horizontalRow k n) (D.pushforward e)) (length ν) →
        horizontalFloor μ ρ (b n) ≤ ν ∧ ν ≤ b n := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk' : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending _ hk'
  have he : V.Eventually E := hle _ ((Ideal.finiteSet ℕ).eventually_of_forall hE)
  have hre : V.Eventually (range e) :=
    hle _ (show K.Eventually (range e) from
      (Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨m,rfl⟩)
  obtain ⟨ν,_,hν⟩ := ultra_tcf_indexed
    (show ∀ i, (horizontalRow k 0 i).IsRegular from fun i => rowArray_regular hk _) hv
  have hν' := (hs 0).1 V hv hle ν hν
  rw [hb,horizontalFloor,if_pos ht] at hν'
  have heq := le_antisymm hν'.2 hν'.1
  rw [heq] at hν
  obtain ⟨g,D,hg,hm,hd,hfree,_,hgraph⟩ := h.ladder_graph hk hp hw hB hv he hν hn
    e hi.injective hre L hl
  have hd' : (Ideal.finiteSet ℕ).Le D := by
    intro A ha
    obtain ⟨m,hm⟩ := ((Ideal.finiteSet_small_iff A).mp ha).exists_le
    exact D.subset_small (hfree m) fun n hA => (hm n hA).not_gt
  exact ⟨g,D,hg,hm,hd,hd',hgraph,fun n =>
    (hs n).1 _ (hd.pushforward _) (Ideal.pushforward_mono hd' e)⟩

end InfinitaryCombinatorics.PCF

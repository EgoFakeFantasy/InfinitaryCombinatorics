import InfinitaryCombinatorics.PCF.RereadTerminalLabels

/-!
# Exact bounded-ideal products on every cofinal earlier subfamily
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
  {Y₀ : ℕ → Set (Point δ)} {a₀ : ℕ → Cardinal.{u}} {d₀ : ℕ}
  {H : ℕ → Point δ → Ideal (Point δ)} {c : ℕ → Point δ → Cardinal.{u}}
  {s₀ : ℕ → Point δ} {κ : Cardinal.{u}} {R₀ : Set (Point δ)}
  {J : Point δ → ℕ → Point δ → Ideal (Point δ)}
  {M : Point δ → ℕ} {Z₀ : Point δ → Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {Q S A₁ D₁ E₁ : Set (Point δ)}
  {A₀ : Set (Point δ × ℕ)}
theorem prefix_cut_exists (hi : i ∈ StrictLimitPoints S) :
    ∃ W, CutLaw S i W := by
  have hl : i ∈ StrictLimitPoints (S ∩ Iio i) := by
    refine ⟨hi.1,fun l ht => ?_⟩
    obtain ⟨j,hj,h1,h2⟩ := hi.2 l ht
    exact ⟨j,⟨hj,h2⟩,h1,h2⟩
  obtain ⟨W,hW,hle⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hl)
  exact ⟨W,(cutWindow.law hW hle Subset.rfl).1⟩

theorem RelayTable.every_tail (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hi : i ∈ relaySites k μ G E Q)
    (hc : CutLaw (relaySites k μ G E Q) i U) :
    HasTrueCofinality (frame b U) (length (b i)) := by
  obtain ⟨τ,_,ht⟩ := ultra_tcf_indexed (fun j => (h.progressive hk hp j).1) hc.ultra
  have he := (h.maximum hk hp hG hs hc ht).unique ((h.active i hi).top hk hp hG hs)
  exact he ▸ ht

/-- The ideal is the actual bounded cut, not one selected ultrafilter.
The earlier cofinal subfamily can also be prescribed afterwards. -/
theorem RelayTable.bounded (h : RelayTable k μ G E Q V b)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hs : Q ⊆ E)
    (hi : i ∈ relaySites k μ G E Q)
    (hS : S ⊆ relaySites k μ G E Q) (hl : i ∈ StrictLimitPoints S) :
    HasTrueCofinality (frame b (cutWindow (S ∩ Iio i) i hl.1)) (length (b i)) := by
  obtain ⟨W,hW⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => (h.progressive hk hp j).1)
    (fun j => (h.progressive hk hp j).2) (cutWindow.positive hW hW.sites)
  intro Z hZ hz
  exact h.every_tail hk hp hG hs hi ((cutWindow.law hZ hz Subset.rfl).1.enlarge hS)

end InfinitaryCombinatorics.PCF

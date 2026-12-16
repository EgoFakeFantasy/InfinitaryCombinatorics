import InfinitaryCombinatorics.PCF.OwnerBands

/-!
# The owner exclusion includes actual split endpoints and all original inner lengths
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}

theorem OwnerTest.endpoint_mem (w : OwnerTest d g η Z q m n j) :
    η m j ∈ ownerSpectrum Z q (endpointCofs (g m)) j := by
  rw [w.profile]
  exact Set.mem_insert _ _

theorem OwnerTest.not_original (w : OwnerTest d g η Z q m n j) :
    η m j ≠ L n j ∧ ∀ l ∈ ownerPacket Z q j, η m j ≠ horizontalRow k n l := by
  have hx := Set.disjoint_left.mp w.avoid w.endpoint_mem
  rw [w.raw] at hx
  exact ⟨fun he => hx (Or.inl he),fun l hl he => hx (Or.inr ⟨l,hl,he.symm⟩)⟩

theorem OwnerBands.inj (w : OwnerBands i d g η Z q h u) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
      ∀ m ≤ u j, ∀ n ≤ u j, η m j = η n j → (d m).rank = (d n).rank := by
  refine ((Ideal.finiteSet ℕ).pushforward e).eventually_mono w.tests ?_
  intro j hj m hm n hn he
  by_contra hne
  have ht := hj m hm n hn
  exact Set.disjoint_left.mp (ht.separate hne) ht.endpoint_mem
    (he.symm ▸ (hj n hn n hn).endpoint_mem)

end InfinitaryCombinatorics.PCF

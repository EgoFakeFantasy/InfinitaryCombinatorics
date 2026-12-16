import InfinitaryCombinatorics.PCF.OwnerSamples

/-!
# A single diverging owner budget for the full Cartesian square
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

structure OwnerBands (i : Point δ) (d : ℕ → ProfileRequest k e x L c a R)
    (g : ℕ → Point δ → Ordinal.{u}) (η : ℕ → Point δ → Cardinal.{u})
    (Z : Set (Point δ)) (q : Point δ → Point δ) (h u : Point δ → ℕ) : Prop where
  source : ∀ m, EndpointSource (d m) i q (g m) (η m)
  grow : HeightDiverges ((Ideal.finiteSet ℕ).pushforward e) u
  budget : ∀ j, u j ≤ h j
  tests : ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j =>
    ∀ m ≤ u j, ∀ n ≤ u j, OwnerTest d g η Z q m n j

theorem SharedCutWitness.bands (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (v : ProfileRectangle k i Y Z e x q h (fun m => (d m).rank) g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hs : ∀ m, EndpointSource (d m) i q (g m) (η m)) :
    ∃ u, OwnerBands i d g η Z q h u := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let P₀ (s : ℕ) (j : Point δ) := ∀ m ≤ s, ∀ n ≤ s, OwnerTest d g η Z q m n j
  have ht (s) : J.Eventually (P₀ s) :=
    owner_eventually_below (P₀ := fun m j => ∀ n ≤ s, OwnerTest d g η Z q m n j)
      (fun m => owner_eventually_below (w.owner_test v hk hs m) s) s
  obtain ⟨u,hu,hv⟩ := ladder_screen_ceiling w.source.increasing.injective ht
  refine ⟨fun j => min (u j) (h j),hs,?_,fun _ => min_le_right _ _,?_⟩
  · exact fun n => J.eventually_mono (J.eventually_and (hu n) ((w.owner_growth v) n))
      fun _ hh => lt_min hh.1 hh.2
  exact J.eventually_mono hv fun _ hj => hj _ (min_le_left _ _)

end InfinitaryCombinatorics.PCF

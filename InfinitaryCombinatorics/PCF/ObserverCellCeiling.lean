import InfinitaryCombinatorics.PCF.ObserverCellLift

/-!
# Realize and detect the cell colour on the observer core
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
  {q r₀ : ℕ} {B B' : Set (Point δ)}
theorem ObserverAtlas.colour_at (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i) :
    TailRowLevel k (observerCell k G E S H n m) i n m := by
  obtain ⟨U,hU,ht⟩ := h.read n hn m hm i hi
  exact ⟨U,h.concentrate hk hp hn hi hg hU ht,ht⟩

theorem ObserverAtlas.detect (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hq : q ∈ observedHeights k G E S n)
    (hi : i ∈ H) (hg : GatesBelow k G H i)
    (hw : TailRowLevel k (observerCell k G E S H n m) i n q) : m = q := by
  obtain ⟨U,hU,ht⟩ := hw
  have hv := h.concentrate hk hp hn hi hg (hU.enlarge (fun _ hj => hj.1)) ht
  by_contra hne
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun _ hj => hne (observerCell_unique hm hq hj.1.1 hj.2.1))
    (U.eventually_and hU.sites hv.sites)

end InfinitaryCombinatorics.PCF

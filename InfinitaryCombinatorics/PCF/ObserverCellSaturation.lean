import InfinitaryCombinatorics.PCF.ObserverLiftSupport

/-!
# An arbitrary generator sees a cofinal part of the cell iff it contains the whole observer colour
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
  {ρ ξ : Cardinal.{u}} {γ : ℕ → Cardinal.{u}}
theorem ObserverAtlas.cell_saturation (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) :
    IsCofinal {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν} ↔
      ∀ l ∈ H, (l,m+1) ∈ G ν := by
  constructor
  · intro hy
    exact h.lift_support hd hu hk hp hn hm
      (h.persistent hd hu hk hp hg hc hn hm (fun _ hj => hj.1) hy) (fun _ hj => hj.2)
  intro he t
  obtain ⟨j,hj,ht⟩ := h.cell_cofinal hd hu hk hp hn hm t
  obtain ⟨l,hl,_,hgate⟩ := hj.2.1
  exact ⟨j,⟨hj,h.observer.system.transitive _ (l,m+1) (he l hl) hgate⟩,ht⟩

/-- No top generator can cut a single cell into two cofinal parts. -/
theorem ObserverAtlas.cell_total (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n)
    (hy : IsCofinal {j ∈ observerCell k G E S H n m | (j,n+1) ∈ G ν}) :
    ∀ j ∈ observerCell k G E S H n m, (j,n+1) ∈ G ν := by
  have hrow := (h.cell_saturation hd hu hk hp hg hc hn hm).mp hy
  intro j hj
  obtain ⟨l,hl,_,hgate⟩ := hj.2.1
  exact h.observer.system.transitive _ (l,m+1) (hrow l hl) hgate

end InfinitaryCombinatorics.PCF

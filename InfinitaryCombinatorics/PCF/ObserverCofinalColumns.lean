import InfinitaryCombinatorics.PCF.ObserverCellSaturation

/-!
# Cofinal hits in an eligible column force an observer response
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
theorem ObserverAtlas.cofinal_hit (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n)
    (hy : IsCofinal {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν}) :
    ∃ m ≥ n, ∀ l ∈ H, (l,m+1) ∈ G ν := by
  let Y := {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν}
  have hs : Y ⊆ terminalFloor k G E n := fun _ hj => hj.1
  obtain ⟨m,hm⟩ := ((h.source n hn).restrict hs).peak hd hu hk hp hg hc hy
  exact ⟨m,hm.1,h.lift_support hd hu hk hp hn ⟨Y,hs,hy,hm⟩ hm (fun _ hj => hj.2)⟩

theorem ObserverAtlas.missed_column (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ a : ℕ, ∀ n ≥ a, ¬ IsCofinal {j ∈ terminalFloor k G E n | (j,n+1) ∈ G ν} := by
  obtain ⟨b,hb⟩ := missing_pure_tail hk hw h.observer.system hmiss
  refine ⟨max (d+1) b,?_⟩
  intro n hn hcof
  obtain ⟨m,hm,he⟩ := h.cofinal_hit hd hu hk hp hg hc
    (Nat.lt_of_succ_le ((le_max_left _ _).trans hn)) hcof
  exact hb m (((le_max_right _ _).trans hn).trans hm) (he i hi)

end InfinitaryCombinatorics.PCF

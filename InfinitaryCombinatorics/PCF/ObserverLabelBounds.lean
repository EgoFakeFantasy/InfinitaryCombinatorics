import InfinitaryCombinatorics.PCF.ObserverPrincipalClub

/-!
# Lift fixed colours back to the source and catch the entire late source prefix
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
/-- Every permitted response really is attained on the original
input floor at the external cut, with an actual tail law. -/
theorem ObserverCut.attain (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) (hU : CutLaw H i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν)) :
    ∃ W, CutLaw (terminalFloor k G E n) i W ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν) :=
  hU.substitute_height hk hp (h.atlas.read n hn m hm) ht

theorem ObserverCut.absorb (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hm : m ∈ observedHeights k G E S n) (hU : CutLaw H i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length ν))
    (hl : l ∈ H) (hli : l < i) :
    G (finStep (k l) (m+1)) ⊆ G ν := by
  have hG := h.atlas.observer.system
  have he := U.eventually_and (U.eventually_and hU.sites (hU.finalSeg l hli))
    (pairedRow_generator hk hp hG hU.ultra ht)
  refine hG.transitive ν (l,m+1) ?_
  by_contra hneg
  exact hU.ultra.1.not_eventually_of_forall_not
    (fun j hj => hneg (hG.transitive ν (j,m+1) hj.2
      (h.atlas.nested n hn m hm _ hj.1.1.1 l hl hj.1.2))) he

theorem ObserverCut.late_cover (h : ObserverCut k μ G E S H d t i τ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ m, HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length (w m)))
    (hj : j ∈ terminalFloor k G E n) (htj : t < j) (hji : j < i) :
    ∃ m ∈ observedHeights k G E S n, (j,n+1) ∈ G (w m) := by
  obtain ⟨m,hm,l,hl,hli,he⟩ := h.inside n hn j hj htj hji
  exact ⟨m,hm,h.absorb hk hp hn hm hU (hw m) hl hli he⟩

end InfinitaryCombinatorics.PCF

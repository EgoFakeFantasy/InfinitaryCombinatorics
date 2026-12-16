import InfinitaryCombinatorics.PCF.ObserverTailBound

/-!
# Pass to and from the true terminal coordinate on every original site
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
theorem eligible_entry (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hs : JechSystem (rowArray k) G) (hj : j ∈ E) :
    ∃ a : ℕ, ∀ n ≥ a, j ∈ terminalFloor k G E n := by
  obtain ⟨a,ha⟩ := omegaStep_tail (hk j) (rowArray_regular hk) (rowArray_progressive hk hp)
    (hw j) (r := fun n => (j,n+1)) (fun _ => rfl) (hs.generates _)
  exact ⟨a,fun _ hn => ⟨hj,fun m hm => ha m (hn.trans hm)⟩⟩

theorem ObserverAtlas.hit_tail (h : ObserverAtlas k μ G E S H d)
    (he : ∀ l ∈ H, (l,0) ∈ G ν) :
    ∃ t, ∀ n > d, ∀ j ∈ terminalFloor k G E n, t < j → (j,n+1) ∈ G ν := by
  obtain ⟨t,ht⟩ := h.capture
  refine ⟨t,?_⟩
  intro n hn j hj htj
  obtain ⟨m,hm,l,hl,_,hmem⟩ := ht n hn j hj htj
  have hs := h.observer.system
  have hhi := h.observer.plateau.tail l (h.sub hl) m
    (hn.le.trans (h.lower n hn m hm))
  exact hs.transitive _ (l,m+1) (hs.transitive _ (l,0) (he l hl) hhi) hmem

theorem ObserverAtlas.hit_terminal (h : ObserverAtlas k μ G E S H d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : ∀ l ∈ H, (l,0) ∈ G ν) :
    ∃ t, ∀ j ∈ E, t < j → (j,0) ∈ G ν := by
  obtain ⟨t,ht⟩ := h.hit_tail he
  refine ⟨t,?_⟩
  intro j hj htj
  by_contra hn
  obtain ⟨a,ha⟩ := missing_pure_tail hk hw h.observer.system hn
  obtain ⟨b,hb⟩ := eligible_entry hk hp hw h.observer.system hj
  let n := max (d+1) (max a b)
  exact ha n ((le_max_left _ _).trans (le_max_right _ _))
    (ht n (Nat.lt_of_succ_le (le_max_left _ _)) j
      (hb n ((le_max_right _ _).trans (le_max_right _ _))) htj)

end InfinitaryCombinatorics.PCF

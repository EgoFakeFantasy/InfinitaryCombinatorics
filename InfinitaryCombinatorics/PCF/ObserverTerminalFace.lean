import InfinitaryCombinatorics.PCF.ObserverTailThreshold

/-!
# The cofinal observer test is total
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
theorem ObserverAtlas.missed_terminal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hi : i ∈ H) (hmiss : (i,0) ∉ G ν) :
    ∃ t, ∀ j ∈ E, t < j → (j,0) ∉ G ν := by
  obtain ⟨t,a,ha⟩ := h.missed_tail hd hu hk hp hg hc hw hi hmiss
  refine ⟨t,?_⟩
  intro j hj htj he
  obtain ⟨b,hb⟩ := eligible_entry hk hp hw h.observer.system hj
  have hx := hb (max a b) (le_max_right _ _)
  exact ha _ (le_max_left _ _) j hx htj
    (h.observer.system.transitive _ (j,0) he (hx.2 _ le_rfl))

theorem ObserverAtlas.cofinal_iff (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hsub : H ⊆ E) :
    IsCofinal {j ∈ E | (j,0) ∈ G ν} ↔ ∀ i ∈ H, (i,0) ∈ G ν := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  constructor
  · intro he i hi
    by_contra ha
    obtain ⟨t,ht⟩ := h.missed_terminal hd hu hk hp hg hc hw hi ha
    obtain ⟨l,htl⟩ := exists_gt t
    obtain ⟨j,hj,hlj⟩ := he l
    exact ht j hj.1 (htl.trans_le hlj) hj.2
  intro hx t
  obtain ⟨j,hj,ht⟩ := stationary_isCofinal h.stationary t
  exact ⟨j,⟨hsub hj,hx j hj⟩,ht⟩

end InfinitaryCombinatorics.PCF

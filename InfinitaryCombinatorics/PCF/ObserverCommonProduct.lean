import InfinitaryCombinatorics.PCF.ObserverTailIdeal

/-!
# True cofinality for all prescribed eligible laws on the original domain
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
theorem ObserverAtlas.top_terminal (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : ObserverValue G H τ) (hs : ∀ y, #I < rowArray k y)
    (hK : K.IsProper) (he : K.Eventually fun t => e t ∈ E)
    (hco : ∀ j, K.Eventually fun t => j < e t) :
    HasTrueCofinality (frame (fun t => horizontalRow k 0 (e t)) K) (length τ) := by
  refine h.observer.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK (fun t => (e t,0)) ?_ ?_
  · obtain ⟨j,hj⟩ := h.hit_terminal hk hp hw ht.accept
    exact K.eventually_mono (K.eventually_and he (hco j)) fun _ hh => hj _ hh.1 hh.2
  intro ν hν
  obtain ⟨l,hl,hmiss⟩ := ht.reject ν hν
  obtain ⟨j,hj⟩ := h.missed_terminal hd hu hk hp hg hc hw hl hmiss
  exact K.eventually_mono (K.eventually_and he (hco j)) fun _ hh => hj _ hh.1 hh.2

/-- No ultrafilter, Fubini or graph selector assumption on the given
proper ideal. The original eligibility condition is kept explicitly. -/
theorem ObserverAtlas.top_raw (h : ObserverAtlas k μ G E S H d)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ht : ObserverValue G H τ) (hs : ∀ y, #I < rowArray k y)
    (hK : K.IsProper) (he : K.Eventually fun t => e t ∈ terminalFloor k G E (d' t))
    (hco : ∀ j, K.Eventually fun t => j < e t) (hd' : HeightDiverges K d') :
    HasTrueCofinality (frame (fun t => finStep (k (e t)) (d' t+1)) K) (length τ) := by
  refine h.observer.system.sandwich_readout (rowArray_regular hk)
    (rowArray_progressive hk hp) hs hK (fun t => (e t,d' t+1)) ?_ ?_
  · obtain ⟨j,hj⟩ := h.hit_tail ht.accept
    exact K.eventually_mono (K.eventually_and he (K.eventually_and (hco j) (hd' d)))
      fun _ hh => hj _ hh.2.2 _ hh.1 hh.2.1
  intro ν hν
  obtain ⟨l,hl,hmiss⟩ := ht.reject ν hν
  obtain ⟨j,a,hj⟩ := h.missed_tail hd hu hk hp hg hc hw hl hmiss
  exact K.eventually_mono (K.eventually_and he (K.eventually_and (hco j) (hd' a)))
    fun _ hh => hj _ hh.2.2.le _ hh.1 hh.2.1

end InfinitaryCombinatorics.PCF

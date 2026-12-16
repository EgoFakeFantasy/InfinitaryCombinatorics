import InfinitaryCombinatorics.PCF.PeakReflection

/-!
# One eventual generator identity simultaneously at every retained station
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
/-- The threshold depends on the tested generator but on neither
the station nor the law. Even generators above the ambient μ are
included. No single threshold for every generator is asserted. -/
theorem PeakGeneratorGrid.uniform_trace (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (ν : Cardinal.{u}) :
    ∃ d, ∀ n ≥ d, ∀ j ∈ H, ((j,p n+1) ∈ G ν ↔ (j,0) ∈ G ν) := by
  let S := {j ∈ H | (j,0) ∉ G ν}
  by_cases hs : S.Nonempty
  · let l := wellFounded_lt.min S hs
    have hl : l ∈ S := wellFounded_lt.min_mem S hs
    obtain ⟨d,hd⟩ := h.first_omission hk hw hl.1 hl.2
    refine ⟨d,fun n hn j hj => ⟨?_,fun he => h.down hj he n⟩⟩
    intro he
    by_contra hout
    exact hd n hn j hj (wellFounded_lt.min_le (show j ∈ S from ⟨hj,hout⟩)) he
  exact ⟨0,fun n _ j hj =>
    ⟨fun _ => Classical.byContradiction fun hn => hs ⟨j,hj,hn⟩,fun he => h.down hj he n⟩⟩

theorem PeakGeneratorGrid.same_trace (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : K.Eventually fun t => e t ∈ H) (hd : HeightDiverges K d')
    (ν : Cardinal.{u}) :
    K.Eventually fun t => ((e t,p (d' t)+1) ∈ G ν ↔ (e t,0) ∈ G ν) := by
  obtain ⟨a,ha⟩ := h.uniform_trace hk hw ν
  exact K.eventually_mono (K.eventually_and he (hd a))
    fun t ht => ha _ ht.2.le _ ht.1

end InfinitaryCombinatorics.PCF

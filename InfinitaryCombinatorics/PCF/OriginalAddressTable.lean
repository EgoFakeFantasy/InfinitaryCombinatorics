import InfinitaryCombinatorics.PCF.LateCutFlatten

/-!
# The addresses of the actual inner readings, with no triangularity assumption
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
def ActualAddressTable (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u}) (T : Set (Point δ))
    (W : Point δ → Ideal (Point δ)) (s : ℕ → Point δ → Point δ) : Prop :=
  ∀ n j, j ∈ T → ∀ γ < μ, HasTrueCofinality (frame (horizontalRow k (n+1)) (W j))
    (length γ) → finStep (k (s n j)) (n+1) = γ

theorem LateCutKernel.table (v : LateCutKernel k E T a W)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G E d) :
    ∃ s, ActualAddressTable k μ T W s := by
  classical
  have aux (n : ℕ) (j : Point δ) : ∃ t : Point δ, j ∈ T → ∀ γ < μ,
      HasTrueCofinality (frame (horizontalRow k (n+1)) (W j)) (length γ) →
      finStep (k t) (n+1) = γ := by
    obtain ⟨γ,_,ht⟩ := (h.reading (n+1)).realize (v.ultra j)
    by_cases hb : j ∈ T ∧ γ < μ
    · have hn : ¬(W j).Small E := fun hh =>
        ((v.ultra j).small_iff_not_eventually _).mp hh
        ((W j).eventually_mono (v.actual j hb.1).1.sites fun _ hj => hj.1)
      obtain ⟨t,he⟩ := q.rows n γ hb.2 ⟨W j,v.ultra j,hn,ht⟩
      exact ⟨t,fun _ _ _ hv => he.trans (unique_tcf _ ht hv)⟩
    refine ⟨j,fun hj ν hν hv => (hb ⟨hj,?_⟩).elim⟩
    exact (unique_tcf _ ht hv).trans_lt hν
  choose s hs using aux
  exact ⟨s,hs⟩

end InfinitaryCombinatorics.PCF

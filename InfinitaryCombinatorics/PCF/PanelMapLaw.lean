import InfinitaryCombinatorics.PCF.CountablePanelMap

/-!
# Simultaneous spectral comparison on every original tail law

The comparison comes from actual generator membership. No
general monotonicity of true cofinality under pointwise
increase of the regular factors would be valid here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

  {F : ℕ → Set (Point δ)} {Y : Set (Point δ)}
theorem AtlasMap.large (h : AtlasMap k B T i F g) (hu : CutLaw T i U) :
    (U.pushforward g).Eventually (⋃ n, F n : Set (Point δ)) :=
  U.eventually_mono hu.sites fun j hj => (h j hj).1

theorem AtlasMap.compare (h : AtlasMap k B T i F g)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : CutLaw T i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length ν))
    (hv : HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward g)) (length γ)) :
    ν ≤ γ := by
  have he : U.Eventually fun j => (g j,0) ∈ B γ :=
    terminal_generator_large hk hp hB (hu.ultra.pushforward g) hv
  exact terminal_le_of_mem hk hp hB hu.ultra ht
    (U.eventually_mono (U.eventually_and hu.sites he) fun j hj =>
      hB.transitive _ (g j,0) hj.2 (h j hj.1).2)

theorem FloorAtlas.read (h : FloorAtlas k B R T i τ F)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hr : R ⊆ E) (ht : PrefixTop k E i τ)
    (hy : OnSupport (horizontalRow k 0) (⋃ n, F n) ν) :
    ν ≤ τ ∧ AtTail (horizontalRow k 0) R i ν := by
  have he := (hy.mono (show (⋃ n, F n) ⊆ tailImage (horizontalRow k 0) R i from
    fun _ hx => (h.true_value hx).2)).tailImage_lift (fun j => rowArray_regular hk (j,0))
      (fun j => (hp j).trans (base_lt_horizontalRow k 0 j))
  refine ⟨?_,he⟩
  obtain ⟨W,hW,hv⟩ := he
  exact ht.2 _ ((hW.enlarge hr).on_prefix hv)

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.PeakGeneratorGrid

/-!
# An actual pure reading controls its entire earlier peak row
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
theorem PeakGeneratorGrid.cover (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : CutLaw H i U) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hj : j ∈ H) (hji : j < i) : (j,p n + 1) ∈ G ν := by
  have he := U.eventually_and (U.eventually_and hu.sites (hu.finalSeg _ hji))
    (pairedRow_generator hk hp h.system hu.ultra ht)
  by_contra hn
  apply hu.ultra.1.not_eventually_of_forall_not _ he
  intro t ht'
  exact hn (h.system.transitive _ (t,p n+1) ht'.2 (h.nested _ ht'.1.1.1 j hj ht'.1.2 n))

theorem PeakGeneratorGrid.maximum (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hu : CutLaw H i U) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hs : OnSupport (pairedRow k (fun _ => p n)) (H ∩ Iio i) τ) : τ ≤ ν := by
  obtain ⟨W,hW,hs,hw⟩ := hs
  exact pairedRow_le_of_generator hk hp h.system hW hw (W.eventually_mono
    ((hW.small_or_compl_small _).resolve_left hs) fun _ hj => h.cover hk hp hu n ht hj.1 hj.2)

theorem PeakGeneratorGrid.equal (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    {W : Ideal (Point δ)} (hu : CutLaw H i U) (hw : CutLaw H i W) (n : ℕ)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U) (length ν))
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => p n)) W) (length τ)) : ν = τ :=
  le_antisymm (h.maximum hk hp hw n hv
    ⟨U,hu.ultra,fun hn => (hu.ultra.small_iff_not_eventually _).mp hn hu.sites,ht⟩)
    (h.maximum hk hp hu n ht
      ⟨W,hw.ultra,fun hn => (hw.ultra.small_iff_not_eventually _).mp hn hw.sites,hv⟩)

end InfinitaryCombinatorics.PCF

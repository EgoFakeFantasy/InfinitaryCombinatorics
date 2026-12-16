import InfinitaryCombinatorics.PCF.PeakBoundaryLift

/-!
# Fixed numerical colours on arbitrary index spaces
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
theorem PeakGeneratorGrid.fixed_readout (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => p (d' l) = p n) :
    HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K) (length τ) ↔
      HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (K.pushforward e))
        (length τ) := by
  refine h.system.readout_transport (rowArray_regular hk) (rowArray_progressive hk hp)
    hs (PeakReadings.point_size hk hp)
    hK e (fun l => (e l,p (d' l)+1)) (fun j => (j,p n+1)) ?_
  intro ν
  exact K.eventually_mono he fun l hl => by simp only [hl]

theorem PeakGeneratorGrid.colour_support (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hs : ∀ y, #I < rowArray k y) (hK : K.IsUltrafilterDual)
    (he : K.Eventually fun l => e l ∈ X) (hf : K.Eventually fun l => p (d' l) = p n)
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) :
    OnSupport (pairedRow k (fun _ => p n)) X τ := by
  have hu := hK.pushforward e
  exact ⟨_,hu,fun hn => (hu.small_iff_not_eventually _).mp hn he,
    (h.fixed_readout hk hp hs hK.1 hf).mp ht⟩

theorem PeakSeparation.colour_lt_impossible (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hv : τ < μ)
    (ho : OnSupport (pairedRow k (fun _ => p n)) H τ)
    (hi : OnSupport (pairedRow k (fun _ => p m)) (C ∩ Ioi t) τ)
    (hlt : p n < p m) : False := by
  obtain ⟨l,hl,he⟩ := h.low_contained hd hk hp hg hv ho
  obtain ⟨U,hu,hn,ht⟩ := hi
  have ha := U.eventually_and ((hu.small_or_compl_small _).resolve_left hn)
    (pairedRow_generator hk hp h.system hu ht)
  exact hu.1.not_eventually_of_forall_not (fun j hj =>
    hs j hj.1.1 hj.1.2 l hl n (p m) hlt (he hj.2)) ha

end InfinitaryCombinatorics.PCF

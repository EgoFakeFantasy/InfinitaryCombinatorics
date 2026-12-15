import InfinitaryCombinatorics.PCF.PeakGeneratorCovers

/-!
# Pure row addresses at external accumulation cuts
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
/-- All rows keep the same original support H and the same upper
terminal reading τ. The assigned address x n is a global one and is
not asserted to equal i. -/
structure PeakReadings (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (H : Set (Point δ))
    (p : ℕ → ℕ) (i : Point δ) (τ : Cardinal.{u}) (x : ℕ → Point δ) : Prop where
  grid : PeakGeneratorGrid k μ G H p
  limit : i ∈ StrictLimitPoints H
  below : τ < μ
  terminal : ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)
  row : ∀ n, ∀ U, CutLaw H i U →
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U)
      (length (finStep (k (x n)) (p n+1)))

theorem PeakGeneratorGrid.read (h : PeakGeneratorGrid k μ G H p)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hi : i ∈ StrictLimitPoints H) (hb : τ < μ)
    (ht : ∀ U, CutLaw H i U → HasTrueCofinality (frame (horizontalRow k 0) U) (length τ)) :
    ∃ x, PeakReadings k μ G H p i τ x := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hi
  have hx (n) : ∃ t, HasTrueCofinality (frame (pairedRow k (fun _ => p n)) U)
      (length (finStep (k t) (p n+1))) := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => p n))
      (fun j => finStep_regular (hk j) _) hU.ultra
    have he := terminal_generator_large hk hp h.system hU.ultra (ht _ hU)
    have hle : ν ≤ τ := pairedRow_le_of_generator hk hp h.system hU.ultra hv
      (U.eventually_mono (U.eventually_and hU.sites he) fun t h' =>
        h.system.transitive _ (t,0) h'.2 (h.tail _ h'.1.1 n))
    obtain ⟨t,heq⟩ := h.rows _ ν (hle.trans_lt hb)
      ⟨U,hU.ultra,fun hh => (hU.ultra.small_iff_not_eventually _).mp hh
        (U.eventually_mono hU.sites fun _ hj => hj.1),hv⟩
    subst ν
    exact ⟨t,hv⟩
  choose x hx' using hx
  refine ⟨x,h,hi,hb,ht,?_⟩
  intro n W hW
  obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => p n))
    (fun j => finStep_regular (hk j) _) hW.ultra
  exact h.equal hk hp hW hU n hv (hx' n) ▸ hv

theorem PeakReadings.bounded (h : PeakReadings k μ G H p i τ x)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (n) (ha : A ⊆ H) (hl : i ∈ StrictLimitPoints A) :
    HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (cutWindow (A ∩ Iio i) i hl.1))
      (length (finStep (k (x n)) (p n+1))) := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hl
  apply tcf_of_all_extensions (fun j => finStep_regular (hk j) (p n))
    (fun j => (hp j).trans (lt_finStep_succ _ _)) (cutWindow.positive hU hU.sites)
  intro W hW hw
  exact h.row n W ((cutWindow.law hW hw Subset.rfl).1.enlarge ha)

end InfinitaryCombinatorics.PCF

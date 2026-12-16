import InfinitaryCombinatorics.PCF.PeakVerticalSpectrum

/-!
# The complete test for a genuine sub-μ readout on a late grid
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
/-- Necessary and sufficient, even for a non-ultra ideal. In the
fixed branch the numerical colour p(n), not necessarily the index n,
is fixed. Both branches use the very same marginal. -/
theorem PeakSeparation.readout_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t)) :
    HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K) (length τ) ↔
      (∃ n, (K.Eventually fun l => p (d' l) = p n) ∧
        HasTrueCofinality (frame (pairedRow k (fun _ => p n)) (K.pushforward e))
          (length τ)) ∨
      (HeightDiverges K d' ∧
        HasTrueCofinality (frame (horizontalRow k 0) (K.pushforward e)) (length τ)) := by
  have hj : K.Eventually fun l => e l ∈ H := K.eventually_mono he fun _ hi => hi.1
  constructor
  · intro ht
    by_cases hh : OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ
    · have ha := (hs.divergent_iff h hd hk hp hw hg hv hz hK he ht).mpr hh
      exact Or.inr ⟨ha,(h.marginal hk hp hw hz hK hj ha).mp ht⟩
    obtain ⟨n,hn⟩ := hs.fixed_of_nonterminal h hd hk hp hw hg hv hz hK he ht hh
    exact Or.inl ⟨n,hn,(h.fixed_readout hk hp hz hK hn).mp ht⟩
  rintro (⟨n,hn,hv'⟩ | ⟨ha,hv'⟩)
  · exact (h.fixed_readout hk hp hz hK hn).mpr hv'
  exact (h.marginal hk hp hw hz hK hj ha).mpr hv'

/-- Membership in the ambient late terminal spectrum suffices to
decide a boundary point, even when R is very sparse. -/
theorem PeakSeparation.boundary_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hr : ∀ q ∈ R, q.1 ∈ H ∩ (C ∩ Ioi t)) :
    (∀ a, OnSupport (peakTable k p) (peakTail R a) τ) ↔
      OnSupport (peakTable k p) R τ ∧ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ := by
  have hj : ∀ q ∈ R, q.1 ∈ H := fun q hq => (hr q hq).1
  constructor
  · intro ha
    have hb := (h.boundary hk hp hw hj).mp ha 0
    refine ⟨(ha 0).mono (fun _ hq => hq.1),hb.mono ?_⟩
    rintro j ⟨n,_,hn⟩
    exact (hr (j,n) hn).2
  rintro ⟨hsup,hte⟩
  rcases (h.split_boundary hk hp hw hj).mp hsup with ⟨n,ho⟩|ha
  · exact (hs.disjoint_terminal h hd hk hp hw hg hv
      (ho.mono (fun j hn => hj (j,n) hn)) hte).elim
  exact ha

end InfinitaryCombinatorics.PCF

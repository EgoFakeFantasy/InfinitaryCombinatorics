import InfinitaryCombinatorics.PCF.PeakJointColour

/-!
# Rigidity on the original ideal, not merely on some ultra extension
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
/-- Terminal membership detects divergence for the original proper
ideal. The terminal witness on the right need not have been chosen as a
projection, or even supported on H. -/
theorem PeakSeparation.divergent_iff (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t))
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) :
    HeightDiverges K d' ↔ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ := by
  have hext := fun {J : Ideal I} hJ hl =>
    h.inspect hk hp hw hz hK he ht (J := J) hJ hl
  constructor
  · intro hd'
    obtain ⟨J,hJ,hl⟩ := exists_ultrafilterDual_ideal_extending K hK
    rcases hext hJ hl with ⟨n,hf,_⟩|⟨_,hu⟩
    · exfalso
      have ha : J.Eventually fun l => p n < d' l := hl _ (hd' (p n))
      exact hJ.1.not_eventually_of_forall_not (fun l hx =>
        (hx.1.trans (h.grows (d' l))).ne hx.2.symm) (J.eventually_and ha hf)
    exact hu
  intro hu a
  apply (Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr
  intro J hJ hl
  rcases hext hJ hl with ⟨n,_,ho⟩|⟨hd',_⟩
  · exact (hs.disjoint_terminal h hd hk hp hw hg hv (ho.mono inter_subset_left) hu).elim
  exact hd' a

theorem PeakSeparation.fixed_of_nonterminal (hs : PeakSeparation k G C H p t)
    (h : PeakGeneratorGrid k μ G H p)
    (hd : δ.IsRegular) (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hg : StrictMono k) (hv : τ < μ)
    (hz : ∀ y, #I < rowArray k y) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ H ∩ (C ∩ Ioi t))
    (ht : HasTrueCofinality (frame (fun l => finStep (k (e l)) (p (d' l)+1)) K)
      (length τ)) (hn : ¬ OnSupport (horizontalRow k 0) (C ∩ Ioi t) τ) :
    ∃ n, K.Eventually fun l => p (d' l) = p n := by
  obtain ⟨J,hJ,hl⟩ := exists_ultrafilterDual_ideal_extending K hK
  obtain ⟨n,_,ho⟩ := (h.inspect hk hp hw hz hK he ht hJ hl).resolve_right (fun he => hn he.2)
  refine ⟨n,(Ideal.eventually_iff_forall_ultrafilterDual_extension _ _).mpr ?_⟩
  intro V hV hf
  obtain ⟨m,hg',hi⟩ := (h.inspect hk hp hw hz hK he ht hV hf).resolve_right
    (fun he => hn he.2)
  exact V.eventually_mono hg' fun _ hq => hq.trans (hs.colour_eq h hd hk hp hg hv hi ho)

end InfinitaryCombinatorics.PCF

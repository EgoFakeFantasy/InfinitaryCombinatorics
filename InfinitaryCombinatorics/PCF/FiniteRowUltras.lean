import InfinitaryCombinatorics.PCF.FiniteRowPackets

/-!
# True cofinalities on terminal ultrafilters at a finite-row cut

We distinguish the global row range below μ from the spectrum
of ultrafilters concentrated on a cofinal trace below one cut.
A tail cofinality in the latter spectrum either has a finite
label over the cut, or jumps at least the full finite row height
past the first ω-limit. Compare Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {μ ν : Cardinal.{u}} {k : I → Cardinal.{u}}
  {C T : Set I} {i : I} {n : ℕ}

/-- An ambient ultrafilter containing the prefix of C and every
terminal interval below i, with a prescribed finite-row tcf. -/
def RowCutTcf (k : I → Cardinal.{u}) (C : Set I) (i : I) (n : ℕ)
    (ν : Cardinal.{u}) : Prop :=
  ν.IsRegular ∧ ∃ U : Ideal I, U.IsUltrafilterDual ∧ U.Eventually (· ∈ (C ∩ Iio i : Set I)) ∧
    (∀ j < i, U.Eventually (fun t => j < t)) ∧
    HasTrueCofinality (frame (fun j => finStep (k j) (n+1)) U) (length ν)

/-- A tail label on any subtrace lifts to the ambient index type
with all terminal intervals present in the same ultrafilter. -/
theorem rowCutTcf_of_tail (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #I < k j)
    (hg : StrictMono k) (hs : (k i).IsSingular) (hT : T ⊆ C ∩ Iio i)
    (h : TailWitness (fun j : T => finStep (k j.val) (n+1)) univ (k i) ℵ₀ ν) :
    RowCutTcf k C i n ν := by
  let f (j : I) := finStep (k j) (n+1)
  have hr (j) : (f j).IsRegular := finStep_regular (hk _) n
  obtain ⟨hv,J,hJ,_,_,he,ht⟩ := h
  obtain ⟨U,hU,hle⟩ := exists_ultrafilterDual_ideal_extending _ hJ
  obtain ⟨s⟩ := strict_scale_of_tcf (a := f ∘ (Subtype.val : T → I)) (fun j => hr j.val) ht hv
  have hUf := tcf_of_scale _ hv ((s.withLargerIdeal U hle).toScale hU.isProper)
  let p := (Subtype.val : T → I)
  have hf (j) : #{x // p x = j} < f j :=
    (mk_set_le {x | p x = j}).trans_lt
      (((mk_set_le T).trans_lt (hp j)).trans (lt_finStep_succ _ _))
  refine ⟨hv,_,hU.pushforward p,?_,?_,
    tcf_pushforward_of_small_fibres p (fun _ => rfl) hr hf hU.isProper hv hUf⟩
  · exact U.eventually_of_forall (fun x => hT x.property)
  intro j hj
  apply hle
  apply J.eventually_mono (he _ (finStep_lt (hg hj) hs (n+1)))
  exact fun t ht => hg.lt_iff_lt.mp ((finStep_strictMono_base _).lt_iff_lt.mp ht)

/-- The label of a terminal ultrafilter is in the global spectrum. -/
theorem RowCutTcf.onSupport (h : RowCutTcf k C i n ν) :
    OnSupport (fun j => finStep (k j) (n+1)) C ν := by
  obtain ⟨_,U,hu,hc,_,ht⟩ := h
  exact ⟨U,hu,fun hs => hu.not_small_and_compl_small (· ∈ C)
    ⟨hs,U.eventually_mono hc (fun _ h => h.1)⟩,ht⟩

/-- A genuine jump at a cut is witnessed by just one ultrafilter
on the specified trace, not a cofinality from a different product. -/
def RowEscape (k : I → Cardinal.{u}) (C : Set I) (i : I) (n : ℕ) : Prop :=
  ∃ ν, RowCutTcf k C i n ν ∧ finStep (omegaStep (k i)) (n+1) ≤ ν

/-- An escape either leaves the entire spectrum below μ, or
is realized by a later coordinate at or beyond the ω-limit. -/
theorem RowEscape.gap (h : RowEscape k C i n) (hm : μ.IsSingular)
    (hrow : ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    ∃ ν, RowCutTcf k C i n ν ∧ (Order.succ μ ≤ ν ∨
      ∃ j, omegaStep (k i) ≤ k j ∧ ν = finStep (k j) (n+1)) := by
  obtain ⟨ν,ht,hv⟩ := h
  refine ⟨ν,ht,?_⟩
  rcases lt_or_ge ν μ with hl | hl
  · obtain ⟨j,hj⟩ := hrow ν hl ht.onSupport
    exact Or.inr ⟨j,(finStep_strictMono_base _).le_iff_le.mp (hv.trans_eq hj.symm),hj.symm⟩
  exact Or.inl (Order.succ_le_iff.mpr (hl.lt_of_ne fun he => hm.not_isRegular (he.symm ▸ ht.1)))

end InfinitaryCombinatorics.PCF

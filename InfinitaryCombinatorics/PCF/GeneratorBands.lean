import InfinitaryCombinatorics.PCF.FiniteSuccessorProbes

/-!
# Bands between consecutive generators

For the finite tower in Gitik–Schindler–Shelah, Theorem 2.8,
one needs disjoint bands, not disjoint generators. Subtracting all
earlier generators still leaves a closed set and witnesses on
every support of the relevant label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ τ : Cardinal.{u}} {n : ℕ}
  {B : I → Set I} {g : Fin n → I} {S : Set I}

/-- The j-th generator, omitting every coordinate already covered
at an earlier label in the list. -/
def generatorBand (B : I → Set I) (g : Fin n → I) (j : Fin n) : Set I :=
  {i | i ∈ B (g j) ∧ ∀ l < j, i ∉ B (g l)}

theorem generatorBand_unique {j l : Fin n} {i : I}
    (hj : i ∈ generatorBand B g j) (hl : i ∈ generatorBand B g l) : j = l :=
  le_antisymm (le_of_not_gt fun h => hj.2 _ h hl.1) (le_of_not_gt fun h => hl.2 _ h hj.1)

/-- A supported label occurs at some coordinate in its own band.
Even if all lower generators overlap the current one, their finite
union cannot hide all such coordinates. -/
theorem OnSupport.meets_band (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : SmoothOn a a B) (hg : StrictMono (a ∘ g))
    {j : Fin n} (hw : OnSupport a S (a (g j))) :
    ∃ i ∈ S, i ∈ generatorBand B g j := by
  classical
  obtain ⟨U,hu,hs,ht⟩ := hw
  have he : U.Eventually (· ∈ S) := hu.small_or_compl_small (· ∈ S) |>.resolve_left hs
  have hb : U.Eventually (· ∈ B (g j)) := (hu.small_or_compl_small _).resolve_left
    (ultra_generator hr hp (h.generates _) hu ht)
  by_contra! hn
  let L := Finset.univ.filter (fun l => l < j)
  have hcover : U.Eventually fun i => ∃ l ∈ L, i ∈ B (g l) := by
    refine U.eventually_mono (U.eventually_and he hb) fun i p => ?_
    by_contra! hno
    exact hn i p.1 ⟨p.2,fun l hl => hno l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)⟩
  obtain ⟨l,hl,hL⟩ := hu.exists_eventually_of_finset_cover
    (P := fun l i => i ∈ B (g l)) _ hcover
  have hsmall := (h.generates (g l)).small
  have ht' := (cofBelow_iff a ht _).mp (hsmall U hu (fun h => (hu.small_iff_not_eventually _).mp h hL))
  exact (hg (Finset.mem_filter.mp hl).2).not_ge (Order.lt_succ_iff.mp ht')

/-- The band is closed at the original coordinates whenever the
chosen generators are simultaneously smooth and closed. -/
theorem generatorBand_closed (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : SmoothOn a a B) (hc : ∀ i, pcfClosure a (B i) = B i) (g : Fin n → I)
    (j : Fin n) : pcfClosure a (generatorBand B g j) = generatorBand B g j := by
  apply Set.Subset.antisymm
  · intro i hi
    change OnSupport a (generatorBand B g j) (a i) at hi
    refine ⟨?_,fun l hl hmem => ?_⟩
    · rw [← hc (g j)]
      exact hi.mono fun _ hx => hx.1
    · apply (support_test hr hp (h.generates i)).mp hi
      apply Ideal.subset_small _ (Ideal.empty_small _)
      exact fun z hz => hz.1.2 l hl (h.transitive (g l) i i hmem rfl hz.2)
  exact subset_pcfClosure hr _

/-- No spectral value above the base other than the j-th label
can occur on any subset of the j-th band. -/
theorem generatorBand_only (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (h : SmoothOn a a B) (he : ∀ j, a (g j) = finStep μ (j.val+1))
    {j : Fin n} (hs : S ⊆ generatorBand B g j)
    (ht : μ < τ) (hw : OnSupport a S τ) : τ = finStep μ (j.val+1) := by
  have hle := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
    (h.generates (g j)).small _ (hw.mono fun _ hi => (hs hi).1))
  obtain ⟨l,rfl⟩ := mem_finStep_interval ht (hle.trans_eq (he j))
  let i : Fin n := ⟨l.val,by omega⟩
  have hlt : i ≤ j := by change i.val ≤ j.val; exact Nat.le_of_lt_succ l.isLt
  rcases hlt.eq_or_lt with hEq | hlt
  · exact congrArg (fun z : Fin n => finStep μ (z.val+1)) hEq
  exfalso
  have hg : Generates a (finStep μ (l.val+1)) (B (g i)) := he i ▸ h.generates (g i)
  apply (support_test hr hp hg).mp hw
  apply Ideal.subset_small _ (Ideal.empty_small _)
  exact fun _ hz => (hs hz.1).2 i hlt hz.2

end InfinitaryCombinatorics.PCF

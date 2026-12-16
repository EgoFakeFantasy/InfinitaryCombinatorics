import InfinitaryCombinatorics.PCF.SpectralDiagonal

/-!
# A countable boundary suffices for countable pasting

All the lower blocks may have very large spectra, and their solutions
need not agree on any labels. Only the spectrum above the cuts is counted.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

/-- An enumeration of unsplit representatives for a countable list.
The sequence is padded by empty supports when the list is empty. -/
theorem countable_unsplit_tests (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {D : Set Cardinal.{u}} (hd : D.Countable) (hc : ∀ τ ∈ D, Possible a τ) :
    ∃ T : ℕ → Set I, (∀ n, UnsplitSpectrum a (T n)) ∧
      ∀ τ ∈ D, ∃ n, Generates a τ (T n) := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · refine ⟨fun _ => ∅,?_,fun _ h => h.elim⟩
    rintro _ _ ⟨U,_,h,_⟩
    exact (h U.empty_small).elim
  obtain ⟨f,rfl⟩ := hd.exists_eq_range hn
  have ex (n : ℕ) : ∃ T, UnsplitSpectrum a T ∧ Generates a (f n) T := by
    obtain ⟨S,hs⟩ := progressive_generator hr hp (hc _ (mem_range_self n))
    obtain ⟨T,⟨_,hT⟩,ht⟩ := hs.unsplit_subset hr hp
    exact ⟨_,ht,hT⟩
  choose T ht hg using ex
  refine ⟨T,ht,?_⟩
  rintro _ ⟨n,rfl⟩
  exact ⟨n,hg n⟩

/-- Extend a system on a strict initial block. All labels below the
cut have ambient generators, even with no spectral separation. -/
theorem HasSpectralSystem.initial_rows (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hs : HasSpectralSystem (fun i : {i // a i < μ} => a i.val)) :
    ∃ C : {τ // Possible a τ} → Set I,
      SpectralTransfer a (fun x => x.val) C ∧
      ∀ x, x.val < μ → Generates a x.val (C x) := by
  obtain ⟨C,hC,ht,hx⟩ := HasSpectralSystem.extend_rows (S := {i | a i < μ}) hr hp hs
  refine ⟨fun x => C x.val,SpectralExpansionBound.transfer ?_ hr hp (fun x => x.property),?_⟩
  · intro τ hτ
    obtain ⟨T,hT⟩ := progressive_generator hr hp hτ
    refine ⟨_,hT,(belowIdeal a _).subset_small (hx _ _ hT.small) ?_⟩
    rintro i ⟨x,h,hi⟩
    exact ⟨x.val,h,hi⟩
  intro x h W
  constructor
  · intro hw
    apply (belowIdeal a _).subset_small (ht _ (· ∈ W) hw)
    rintro i ⟨hi,hn⟩
    exact ⟨⟨hi,(Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hw _
      (subset_pcfClosure hr W hi))).trans_lt h⟩,hn⟩
  intro hw
  apply (belowIdeal a _).subset_small ((belowIdeal a _).union_small
    (below_mono a (Order.le_succ _) _ hw) (hC _))
  exact fun i hi => or_iff_not_imp_right.mpr fun hn => ⟨hi,hn⟩

/-- Countable cofinality on the raw side and a countable upper
spectrum, with no bound on the sizes of the spectra below the cut. -/
theorem HasSpectralSystem.of_countable_boundary (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (c : ℕ → Cardinal.{u})
    (hcof : ∀ ν < μ, ∃ n, ν < c n)
    (hs : ∀ n, HasSpectralSystem (fun i : {i // a i < c n} => a i.val))
    (hc : {τ | Possible a τ ∧ μ ≤ τ}.Countable) :
    HasSpectralSystem a := by
  classical
  obtain ⟨T,hT,gen⟩ := countable_unsplit_tests hr hp hc (fun _ h => h.1)
  choose C ht low using fun n => HasSpectralSystem.initial_rows hr hp (hs n)
  let b := fun x : {τ // Possible a τ} => x.val
  let D := fun n (x : {τ // Possible a τ}) => {i | i ∈ T n ∧ Generates a x.val (T n)}
  have hh (n) : SpectralTransfer a b (D n) := by
    apply SpectralExpansionBound.transfer _ hr hp (fun x => x.property)
    intro τ hτ
    obtain ⟨S,hS⟩ := progressive_generator hr hp hτ
    refine ⟨S,hS,?_⟩
    by_cases he : ∃ x, OnSupport a S (b x) ∧ Generates a (b x) (T n)
    · obtain ⟨x,hx,hg⟩ := he
      have le := Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp hS.small _ hx)
      exact (belowIdeal a _).subset_small (below_mono a (Order.succ_le_succ le) _ hg.small)
        (by rintro _ ⟨_,_,hi,_⟩; exact hi)
    apply (belowIdeal a _).subset_small (belowIdeal a _).empty_small
    rintro _ ⟨x,hx,_,hg⟩
    exact he ⟨x,hx,hg⟩
  let B := fun n x => if b x < μ then C n x else D n x
  have tr (n) : SpectralTransfer a b (B n) := by
    intro U p η ν hu h₁ h₂ he
    apply (ht n).union (hh n) U p η ν hu h₁ h₂
    apply U.eventually_mono he
    intro i hi
    unfold B at hi
    split at hi
    · exact Or.inl hi
    exact Or.inr hi
  have lo (ν) (hν : ν < μ) : ∃ n, ∀ x, b x ≤ ν → Generates a (b x) (B n x) := by
    obtain ⟨n,hn⟩ := hcof ν hν
    refine ⟨n,fun x hx => ?_⟩
    rw [show B n x = C n x from if_pos (hx.trans_lt hν)]
    exact low n x (hx.trans_lt hn)
  apply spectral_of_countable_tests hr hp (fun τ h => ⟨⟨τ,h⟩,rfl⟩) tr _ hT
  · intro τ hτ
    rcases lt_or_ge τ μ with hl|hl
    · obtain ⟨n,hn⟩ := lo _ hl
      exact Or.inr ⟨n,fun x hx => ⟨n,le_rfl,hn x hx⟩⟩
    exact Or.inl (gen τ ⟨hτ,hl⟩)
  intro x
  rcases lt_or_ge (b x) μ with hl|hl
  · obtain ⟨n,hn⟩ := lo _ hl
    exact ⟨n,hn x le_rfl⟩
  obtain ⟨n,hn⟩ := gen _ ⟨x.property,hl⟩
  refine ⟨n,?_⟩
  rw [show B n x = D n x from if_neg hl.not_gt,
    show D n x = T n from Set.ext fun _ => and_iff_left hn]
  exact hn

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.MinimaAnchor

/-!
# Last fibre envelopes in the actual array

The bad paired row and all heights above it are tested with the
same generator. The stronger pointwise form of the last hit is
needed because the law may be thinned afterwards.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {U : Ideal I}
  {k : I → Cardinal.{u}} {B : Cardinal.{u} → Set (I × ℕ)} {h : I → ℕ}
  {ν ρ : Cardinal.{u}}

theorem HeightDiverges.mono_eventually {g : I → ℕ} (hd : HeightDiverges U g)
    (hle : U.Eventually fun i => g i ≤ h i) : HeightDiverges U h :=
  fun n => U.eventually_mono (U.eventually_and (hd n) hle) fun _ hi =>
    hi.1.trans_le hi.2

theorem divergent_last_fibre {D : I → ℕ → Prop}
    (he : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, ¬ D i n)
    (hh : U.Eventually fun i => D i (h i)) (hd : HeightDiverges U h) :
    ∃ g : I → ℕ, HeightDiverges U g ∧
      U.Eventually fun i => D i (g i) ∧ ∀ n > g i, ¬ D i n := by
  classical
  obtain ⟨g,hg,hhi⟩ := last_height_hit he hh
  have hs (i : I) : ∃ n, (∃ k > g i, D i k) → g i < n ∧ D i n := by
    by_cases h' : ∃ k > g i, D i k
    · exact ⟨h'.choose,fun _ => h'.choose_spec⟩
    exact ⟨0,fun he' => (h' he').elim⟩
  choose w hw using hs
  let f (i) := if ∃ k > g i, D i k then w i else g i
  have hf : U.Eventually fun i => D i (f i) := by
    apply U.eventually_mono hg
    intro i hi
    unfold f
    split
    · exact (hw i (by assumption)).2
    exact hi
  refine ⟨g,hd.mono_eventually (hhi h hh),
    U.eventually_mono (U.eventually_and hg (hhi f hf)) ?_⟩
  intro i hi
  refine ⟨hi.1,fun n hn hm => ?_⟩
  have h' : ∃ k > g i, D i k := ⟨n,hn,hm⟩
  have heq : f i = w i := if_pos h'
  exact ((hw i h').1).not_ge (heq ▸ hi.2)

/-- The positive finite successor at the indicated height. -/
noncomputable def pairedRow (k : I → Cardinal.{u}) (g : I → ℕ) (i : I) :=
  finStep (k i) (g i + 1)

theorem pairedRow_generator (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν)) :
    U.Eventually fun i => (i,h i+1) ∈ B ν := by
  have h' := ultra_generator (rowArray_regular hk) (rowArray_progressive hk hp)
    (hB.generates _) (hu.pushforward (fun i => (i,h i+1)))
    ((raw_height_iff hk hp hu h ν).mpr ht)
  exact (hu.small_or_compl_small _).resolve_left h'

theorem pairedRow_le_of_generator (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν))
    (hm : U.Eventually fun i => (i,h i+1) ∈ B ρ) : ν ≤ ρ :=
  hB.tcf_le_of_mem (hu.pushforward (fun i => (i,h i+1)))
    ((raw_height_iff hk hp hu h ν).mpr ht) hm

theorem pairedRow_ne_of_avoid (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (pairedRow k h) U) (length ν))
    (hm : U.Eventually fun i => (i,h i+1) ∉ B ρ) : ν ≠ ρ := by
  rintro rfl
  exact hu.1.not_eventually_of_forall_not (fun _ hi => hi.2 hi.1)
    (U.eventually_and (pairedRow_generator hk hp hB hu ht) hm)


end InfinitaryCombinatorics.PCF

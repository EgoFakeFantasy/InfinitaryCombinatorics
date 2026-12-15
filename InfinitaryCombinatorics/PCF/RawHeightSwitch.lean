import InfinitaryCombinatorics.PCF.HeightTranspose

/-!
# A uniform bound independent of the starting base

For a fixed ξ, the height at which a finite row passes ξ can
be bounded simultaneously for every base whose ω-block ends
above ξ. This uses finite predecessor depth, not a cardinal
bound on the number of such bases.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

theorem uniform_finStep_cross (ξ : Cardinal.{u}) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ κ : Cardinal.{u}, ξ < omegaStep κ → ξ < finStep κ (n+1) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height ξ
  refine ⟨m,fun n hn κ hκ => ?_⟩
  by_contra! h
  have hb : ∀ z ≥ n, finStep κ (z+1) ≤ ξ := by
    intro z hz
    induction z,hz using Nat.le_induction with
    | base => exact h
    | succ z hz ih =>
      rw [finStep_succ]
      exact Order.succ_le_iff.mpr (lt_of_le_of_ne ih (hm z (hn.trans hz) κ))
  obtain ⟨z,hz⟩ := below_omegaStep hκ
  exact hz.not_ge (((finStep_strictMono κ).monotone
    (Nat.succ_le_succ (le_max_left z n))).trans (hb _ (le_max_right _ _)))

end InfinitaryCombinatorics.PCF

/-!
## The actual finite rows satisfy the height hypotheses

There is no limit-product computation at an arbitrary initial
segment. The generator at the terminal value of an individual
site contains that site's high finite successors by minimal pp.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {μ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {E : Set I}

theorem raw_height_trap (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ := by
  have ha := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  refine ⟨hu,ha,hs,hB,?_,fun _ hl => rowTail_avoids (r := fun i n => (i,n+1))
    hk hp hw hB hu ht (U.eventually_of_forall fun _ => ⟨0,fun _ _ =>
      (hB.generates _).fiber ha hs rfl⟩) hl⟩
  let z (i : I) := (i,0)
  have hz : U.Eventually fun i => z i ∈ B τ :=
    (hu.small_or_compl_small (z ⁻¹' B τ)).resolve_left
      (ultra_generator (a := rowArray k ∘ z) (fun i => ha (z i))
        (fun i => (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))
        ((hB.generates _).comap z ha
          (fun i => (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))) hu ht)
  apply U.eventually_mono hz
  intro i hi
  obtain ⟨n,hn⟩ := omegaStep_tail (r := fun n => (i,n+1))
    (hk i) ha hs (hw i) (fun _ => rfl) (hB.generates _)
  exact ⟨n,fun m hm => hB.transitive τ (z i) hi (hn m hm)⟩

theorem raw_height_iff (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hu : U.IsUltrafilterDual) (g : I → ℕ) (ν : Cardinal.{u}) :
    HasTrueCofinality
      (frame (rowArray k) (heightLaw U (fun i n => (i,n+1)) g)) (length ν) ↔
    HasTrueCofinality (frame (fun i => finStep (k i) (g i+1)) U) (length ν) := by
  have ha (x) : #I < rowArray k x := by
    rcases x with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  exact readout_tcf_iff (fun i => (i,g i+1)) (rowArray_regular hk) ha hu ν

theorem constants_missing (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hrow : ∀ n : ℕ, ∀ ν < μ, OnSupport (fun i => finStep (k i) (n+1)) E ν →
      ν ∈ range (fun i => finStep (k i) (n+1)))
    (hu : U.IsUltrafilterDual) (he : U.Eventually E) (hlt : τ < μ) :
    ∃ m : ℕ, ∀ n ≥ m, MissingHeight (rowArray k) (fun i j => (i,j+1)) U τ
      (fun _ => n) := by
  obtain ⟨m,hm⟩ := bounded_finStep_height τ
  refine ⟨m,fun n hn ht => ?_⟩
  obtain ⟨i,hi⟩ := hrow n τ hlt ⟨U,hu,fun hs =>
    (hu.small_iff_not_eventually E).mp hs he,(raw_height_iff hk hp hu _ _).mp ht⟩
  exact hm n hn _ hi

end InfinitaryCombinatorics.PCF

/-!
## Failure of recurrence at any minimal-pp block

When all divergent graphs succeed on the given U, every fixed
ω-block of the original bases drops out of the actual horizontal
labels. This is a statement about the genuine U-values of the
unmodified rows, not an arbitrary finite cover by generators.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {χ τ : Cardinal.{u}}
  {B : Cardinal.{u} → Set (I × ℕ)} {U : Ideal I} {b : ℕ → Cardinal.{u}}

theorem HeightTrap.block_escape (h : HeightTrap (rowArray k) (fun i n => (i,n+1)) U B τ)
    (hn : ¬ ∃ g, HeightDiverges U g ∧
      MissingHeight (rowArray k) (fun i n => (i,n+1)) U τ g)
    (ht : ∀ n, HasTrueCofinality
      (frame (rowArray k) (heightLaw U (fun i m => (i,m+1)) (fun _ => n)))
      (length (b n)))
    (hb : ∃ m : ℕ, ∀ n ≥ m, b n < τ)
    (hs : χ.IsSingular) (hp : pseudopower χ = Order.succ χ)
    (hr : τ.IsRegular) (hne : Order.succ χ ≠ τ) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ j, finStep (k j) (n+1) = b n → omegaStep (k j) ≠ χ := by
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · obtain ⟨ξ,hξ,he⟩ := (h.generates.generates _).tail_of_minimal_pp hs h.regular h.prog hp
    obtain ⟨m,hm⟩ := uniform_finStep_cross ξ
    obtain ⟨d,hd⟩ := h.standard_avoid hn hlt
    refine ⟨max m d,fun n hmn j hj hx => ?_⟩
    have hmem : (j,n+1) ∈ B (Order.succ χ) := he (j,n+1)
      (hm n ((le_max_left _ _).trans hmn) _ (hξ.trans_eq hx.symm))
      ((finStep_lt_omegaStep _ _).trans_eq hx)
    have hsub : B (b n) ⊆ B (Order.succ χ) := by
      rw [← hj]
      exact h.generates.transitive _ _ hmem
    exact ultra_generator h.regular h.prog (h.generates.generates _)
      (h.ultra.pushforward _) (ht n) ((heightLaw U (fun i m => (i,m+1))
        (fun _ => n)).subset_small (hd n ((le_max_right _ _).trans hmn)) hsub)
  have ht' : τ < χ := lt_of_le_of_ne (Order.lt_succ_iff.mp hlt) fun h' => by
    exact hs.not_isRegular (h' ▸ hr)
  obtain ⟨d,hd⟩ := hb
  obtain ⟨m,hm⟩ := uniform_finStep_cross τ
  exact ⟨max m d,fun n hmn j hj hx =>
    (hd n ((le_max_right _ _).trans hmn)).not_ge
      ((hm n ((le_max_left _ _).trans hmn) _ (ht'.trans_eq hx.symm)).trans_eq hj).le⟩

end InfinitaryCombinatorics.PCF

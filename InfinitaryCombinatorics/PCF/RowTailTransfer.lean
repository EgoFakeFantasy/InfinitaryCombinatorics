import InfinitaryCombinatorics.PCF.FiniteRowTrace
import InfinitaryCombinatorics.PCF.ExactGluing
import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.SmoothLabels

/-!
# Transporting a prescribed horizontal true cofinality

For the finite-row problem (Gitik–Schindler–Shelah, Sh:805, Theorem 2.7)
the chosen horizontal ultrafilter can be kept throughout compression.
At each horizontal site we may keep *different* cofinal sets of heights.
The conclusion concerns a specific proper ideal before any ultrafilter
extension. No value of a bounded-ideal row product is assumed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {X : Type v} {a k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {U : Ideal I} {q : I → ℕ → X} {H : I → Set ℕ}

/-- Fréchet along the surviving levels at each site, then the given
outer ideal; the coordinates are the *values* of the prescribed map. -/
def rowTailIdeal (U : Ideal I) (q : I → ℕ → X) (H : I → Set ℕ) : Ideal X :=
  U.fubini fun i => (OrdinalProduct.onSet (H i)).pushforward (q i)

theorem rowTailIdeal_eventually {P : X → Prop} :
    (rowTailIdeal U q H).Eventually P ↔
      U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → P (q i n) := by
  simp only [rowTailIdeal,Ideal.fubini_eventually_iff,Ideal.pushforward_eventually_iff,
    OrdinalProduct.onSet_eventually_iff]

theorem rowTailIdeal_proper (hu : U.IsProper)
    (hh : U.Eventually fun i => IsCofinal (H i)) : (rowTailIdeal U q H).IsProper := by
  intro h
  have he : (rowTailIdeal U q H).Eventually (fun _ => False) :=
    (rowTailIdeal U q H).subset_small h (fun _ _ => trivial)
  apply hu.not_eventually_false
  apply U.eventually_mono (U.eventually_and hh (rowTailIdeal_eventually.mp he))
  rintro i ⟨hi,m,hm⟩
  obtain ⟨n,hn,hl⟩ := hi m
  exact hm n hl hn

/-- To contain the entire lower threshold ideal it is enough to
kill its individual generators. The index of generators can be large. -/
theorem JechSystem.below_of_avoids {B : Cardinal.{u} → Set I}
    (hB : JechSystem a B) (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (he : ∀ ρ < τ, U.Small (B ρ)) : Ideal.Le (belowIdeal a τ) U := by
  intro Z hZ
  by_contra hn
  obtain ⟨V,hv,hl,hc⟩ := (SetIdeal.positive_iff_ultra U {i | Z i}).mp hn
  obtain ⟨ρ,_,ht⟩ := ultra_tcf_indexed hr hv
  have hlt := (cofBelow_iff a ht τ).mp (hZ V hv (fun h =>
    (hv.small_iff_not_eventually Z).mp h hc))
  exact ultra_generator hr hp (hB.generates _) hv ht (hl _ (he _ hlt))

variable {B : Cardinal.{u} → Set (I × ℕ)} {r : I → ℕ → I × ℕ}

/-- Once the old coordinate lies in the replacement generator
eventually, the replacements avoid *each* lower generator eventually.
The finite starting height may depend on both site and generator. -/
theorem rowTail_avoids (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hr : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∈ B (rowArray k (r i n)))
    {ρ : Cardinal.{u}} (hlt : ρ < τ) :
    U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, r i n ∉ B ρ := by
  classical
  have ha := rowArray_regular hk
  let g (i : I) := (i,0)
  have hsm : U.Small (g ⁻¹' B ρ) :=
    positive_threshold (rowArray k ∘ g) hu ht (Order.succ_le_iff.mpr hlt) _
      ((hB.generates ρ).comap g ha (fun i =>
        (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _)))).small
  have he : U.Eventually (fun i => (i,0) ∉ B ρ) :=
    U.subset_small hsm fun _ hi => not_not.mp hi
  apply U.eventually_mono (U.eventually_and he hr)
  rintro i ⟨hi,m,hm⟩
  by_contra! h
  apply hi
  rw [← hB.closed ρ]
  apply omegaStep_support (hk i) ha (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
  intro t
  obtain ⟨n,hn,hmem⟩ := h (max t m)
  exact ⟨n,(le_max_left _ _).trans hn,
    hB.transitive _ _ hmem (hm _ ((le_max_right _ _).trans hn))⟩

/-- Compression by actual labels retains the given cofinality for
the full iterated ideal, even after a site-dependent thinning. -/
theorem rowTail_tcf (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (hr : U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m,
      r i n ∈ B τ ∧ (i,n+1) ∈ B (rowArray k (r i n)))
    (hh : U.Eventually fun i => IsCofinal (H i)) :
    τ.IsRegular ∧ HasTrueCofinality (frame (rowArray k) (rowTailIdeal U r H)) (length τ) := by
  have ha := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  apply (hB.generates τ).tcf_of_eventually ha hpr (rowTailIdeal_proper hu.1 hh)
  · apply hB.below_of_avoids ha hpr
    intro ρ hρ
    have hv := rowTail_avoids (r := r) hk hp hw hB hu ht
      (U.eventually_mono hr (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn => (hm n hn).2⟩)) hρ
    have he : (rowTailIdeal U r H).Eventually (fun p => p ∉ B ρ) :=
      rowTailIdeal_eventually.mpr (U.eventually_mono hv (by
        rintro i ⟨m,hm⟩
        exact ⟨m,fun n hn _ => hm n hn⟩))
    exact (rowTailIdeal U r H).subset_small he (fun _ hi h => h hi)
  apply rowTailIdeal_eventually.mpr
  apply U.eventually_mono hr
  rintro i ⟨m,hm⟩
  exact ⟨m,fun n hn _ => (hm n hn).1⟩

end InfinitaryCombinatorics.PCF

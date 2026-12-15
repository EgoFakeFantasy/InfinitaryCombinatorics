import InfinitaryCombinatorics.PCF.RowRectangle

/-!
# A true cofinality on the entire tail rectangle

Every offending law on the rectangle would have a divergent
offending graph on its own projected site law. Uniformity over
all site laws therefore yields a genuine scale on the original
rectangle.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

theorem rowRectangle.true_of_no_miss {K : Ideal I}
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hproper : K.IsProper)
    (hT : ∀ U : Ideal I, U.IsUltrafilterDual → K.Le U → SiteLaw k E τ U)
    (hd : ∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
      ∀ g, HeightDiverges U g →
        HasTrueCofinality (frame (pairedRow k g) U) (length τ)) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ) := by
  have hr := rowArray_regular hk
  have hs := rowArray_progressive hk hp
  obtain ⟨B,hB⟩ := jech_9_5 hr hs
  apply tcf_of_all_extensions hr hs (proper hproper)
  intro W hW hl
  let V := W.pushforward Prod.fst
  have hv : V.IsUltrafilterDual := hW.pushforward _
  have hv' : K.Le V := fst_le hl
  have h := raw_height_trap hk hp hw hB hv (hT V hv hv').terminal
  have hnot (Z : Set (I × ℕ)) (hf : V.Eventually fun i =>
      ∃ m : ℕ, ∀ n ≥ m, (i,n+1) ∉ Z)
      (he : ∀ f, V.Eventually (fun i => (i,f i+1) ∈ Z) →
        ¬ HasTrueCofinality (frame (pairedRow k f) V) (length τ)) :
      W.Small Z := by
    apply (hW.small_iff_not_eventually _).mpr
    intro hz
    obtain ⟨g,hg,hm⟩ := divergent_graph_of_rectangular_hit (project_hit hl hz) hf
    exact he g hm (hd V hv hv' g hg)
  apply ((hB.generates τ).tcf_of_eventually hr hs hW.1 _ _).2
  · apply hB.below_of_avoids hr hs
    exact fun ν hν => hnot (B ν) (h.avoid ν hν) fun _ he ht =>
      hν.not_ge (pairedRow_le_of_generator hk hp hB hv ht he)
  refine hnot (B τ)ᶜ ?_ ?_
  · apply V.eventually_mono h.enter
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn hh => hh (hm n hn)⟩
  exact fun _ he ht => pairedRow_ne_of_avoid hk hp hB hv ht he rfl


end InfinitaryCombinatorics.PCF

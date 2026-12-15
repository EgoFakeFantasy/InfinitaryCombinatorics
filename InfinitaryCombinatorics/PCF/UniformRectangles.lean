import InfinitaryCombinatorics.PCF.RectangularTransfer

/-!
# From fixed site laws to a genuine Fréchet-by-tail rectangle

None of the divergent graphs over any law reading the specified
terminal value may miss it in this case. Thus an entire rectangle
works, including when the site filter is the Fréchet trace itself.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

/-- The original law admits both the ordinary horizontal transpose
and, in every large set, a ladder carrying the terminal product and
the entire two-dimensional tail product with exactly the same value. -/
def UniformRectangles (k : I → Cardinal.{u}) (E : Set I) (τ : Cardinal.{u})
    [LinearOrder I] : Prop :=
  (∀ U : Ideal I, SiteLaw k E τ U →
    FiniteRowTranspose k U τ ∧
      (∀ g, HeightDiverges U g → HasTrueCofinality (frame (pairedRow k g) U) (length τ)) ∧
      ∀ Z : Set I, U.Eventually Z →
        ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E ∩ Z) ∧
          let K := (Ideal.finiteSet ℕ).pushforward e
          HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) K) (length τ) ∧
          HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)) ∧
  ∀ K : Ideal I, K.IsProper → (∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
    SiteLaw k E τ U) → HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length τ)

theorem uniform_rectangles_of_no_miss [LinearOrder I] [WellFoundedLT I]
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hc : {ν | ν < τ ∧ OnSupport (fun i => Order.succ (omegaStep (k i))) E ν}.Countable)
    (hne : τ ∉ range (fun i => Order.succ (omegaStep (k i))))
    (hb : ∀ U, SiteLaw k E τ U → BadHeightBoundary k U τ)
    (hm : ¬ ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ) :
    UniformRectangles k E τ := by
  have hd (U) (hu : SiteLaw k E τ U) (g) (hg : HeightDiverges U g) :
      HasTrueCofinality (frame (pairedRow k g) U) (length τ) := by
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := pairedRow k g)
      (fun i => rowArray_regular hk (i,g i+1)) hu.ultra
    have heq : ν = τ := Classical.byContradiction fun h => hm ⟨ν,⟨U,g,hu,hg,ht⟩,h⟩
    exact heq ▸ ht
  have hh (K : Ideal I) (hK : K.IsProper)
      (hs : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V → SiteLaw k E τ V) :=
    rowRectangle.true_of_no_miss hk hp hw hK hs (fun V hv hl => hd V (hs V hv hl))
  refine ⟨?_,hh⟩
  intro U hu
  refine ⟨?_,hd U hu,?_⟩
  · have hgood (g) (hg : HeightDiverges U g) :=
      (raw_height_iff hk hp hu.ultra g τ).mpr (hd _ hu g hg)
    rcases hb _ hu with ⟨g,hg,hg'⟩|⟨θ,_,f,_,hf,⟨x,hx⟩,_⟩|h
    · exact False.elim (hg'.1 (hgood g hg))
    · exact False.elim (hf.selected x (hgood (f x) (hx x le_rfl)))
    exact h.2
  intro Z hz
  let G (i) := Order.succ (omegaStep (k i))
  have hr (i) : (G i).IsRegular := isRegular_succ ((hk i).trans (lt_omegaStep _).le)
  have hp' (i) : #I < G i := (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hnp (i) : U ≠ Ideal.excludePoint i := by
    rintro rfl
    exact hne ⟨i,unique_tcf _ (principal_tcf G hr i) hu.terminal⟩
  have hcs : {ν | ν < τ ∧ OnSupport G (E ∩ Z) ν}.Countable := by
    apply hc.mono
    rintro ν ⟨hν,hs⟩
    exact ⟨hν,hs.mono inter_subset_left⟩
  obtain ⟨B,hB⟩ := jech_9_5 hr hp'
  obtain ⟨e,he,hz',hs⟩ := synchronized_frechet_trace (X := Unit)
    (a := fun _ => G) (b := fun _ => τ) (l := fun _ => τ) (B := fun _ => B)
    (E := E ∩ Z) (fun _ => hr) (fun _ => hp') (fun _ => hB.generates) hu.ultra hnp
    (U.eventually_and hu.sites hz) (fun _ => hu.terminal) (fun _ => le_rfl) (fun _ => hcs)
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hE : K.Eventually E := (Ideal.finiteSet ℕ).eventually_of_forall fun n => (hz' n).1
  refine ⟨e,he,hz',(hs ()).2 rfl,hh K (Ideal.finiteSet_isProper.pushforward _) ?_⟩
  intro V hv hl
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hv
  obtain ⟨ha,hc'⟩ := (hs ()).1 V hv hl ν ht
  exact ⟨hv,hl _ hE,(le_antisymm hc' ha) ▸ ht⟩


end InfinitaryCombinatorics.PCF

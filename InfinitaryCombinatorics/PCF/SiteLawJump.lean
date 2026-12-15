import InfinitaryCombinatorics.PCF.AdjacentEnvelope

/-!
# Adjacent height jumps selected by minimizing across site laws

The quantifier over all laws reading the same fixed terminal
value is essential. A minimum over a single law is not used as
a lower bound for other laws.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ ν : Cardinal.{u}}
  {Z E : Set I} {U : Ideal I} {g : I → ℕ}

/-- A genuine law realizing the specified terminal value. -/
structure SiteLaw (k : I → Cardinal.{u}) (E : Set I) (τ : Cardinal.{u}) (U : Ideal I) :
    Prop where
  ultra : U.IsUltrafilterDual
  sites : U.Eventually E
  terminal : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)

/-- The spectrum of all divergent graphs over all such laws. -/
def DivergentValue (k : I → Cardinal.{u}) (E : Set I) (τ ν : Cardinal.{u}) : Prop :=
  ∃ (U : Ideal I) (g : I → ℕ), SiteLaw k E τ U ∧ HeightDiverges U g ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ν)

/-- A particular graph is a permanent strict jump point.
In the upward case even a single step puts the value strictly
above the selected one. In the downward case one further step
already gives the terminal value, as does every higher graph. -/
def JumpAt (k : I → Cardinal.{u}) (U : Ideal I) (g : I → ℕ)
    (τ ν : Cardinal.{u}) : Prop :=
  (ν < τ ∧ ∀ h : I → ℕ, (U.Eventually fun i => g i < h i) →
    ∀ ρ, HasTrueCofinality (frame (pairedRow k h) U) (length ρ) → ν < ρ) ∨
  (τ < ν ∧ ∀ h : I → ℕ, (U.Eventually fun i => g i < h i) →
    HasTrueCofinality (frame (pairedRow k h) U) (length τ))

theorem site_jump_of_failure (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hne : ∃ ν, DivergentValue k E τ ν ∧ ν ≠ τ) :
    ∃ (U : Ideal I) (g : I → ℕ) (Z : Set I), SiteLaw k E τ U ∧
      U.Eventually Z ∧ HeightDiverges U g ∧
      ∀ V : Ideal I, SiteLaw k E τ V → V.Eventually Z → HeightDiverges V g →
        ∀ ρ, HasTrueCofinality (frame (pairedRow k g) V) (length ρ) →
          JumpAt k V g τ ρ := by
  classical
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  let R := {ν | DivergentValue k E τ ν ∧ ν ≠ τ}
  obtain ⟨ν,⟨⟨U,h,hu,hd,ht⟩,hne'⟩,hmin⟩ := wellFounded_lt.has_min R hne
  have hlow (V : Ideal I) (hv : SiteLaw k E τ V) (f) (hf : HeightDiverges V f)
      (ρ) (hr : HasTrueCofinality (frame (pairedRow k f) V) (length ρ)) :
      min ν τ ≤ ρ := by
    by_contra! h'
    exact hmin ρ ⟨⟨V,f,hv,hf,hr⟩,(h'.trans_le (min_le_right _ _)).ne⟩
      (h'.trans_le (min_le_left _ _))
  have htrap := raw_height_trap hk hp hw hB hu.ultra hu.terminal
  rcases lt_or_gt_of_ne hne' with hl|hl
  · obtain ⟨g,hg,hz⟩ := divergent_last_fibre (D := fun i n => (i,n+1) ∈ B ν)
      (htrap.avoid ν hl) (pairedRow_generator hk hp hB hu.ultra ht) hd
    refine ⟨U,g,_,hu,hz,hg,?_⟩
    intro V hv hvz hvg ρ hr
    have hb := pairedRow_le_of_generator hk hp hB hv.ultra hr
      (V.eventually_mono hvz fun _ hi => hi.1)
    have heq : ρ = ν := le_antisymm hb ((min_eq_left hl.le) ▸ hlow V hv g hvg ρ hr)
    subst ρ
    refine Or.inl ⟨hl,?_⟩
    intro f hf η hη
    have hd' := hvg.mono_eventually (h := f) (V.eventually_mono hf fun _ hi => hi.le)
    have hne'' := pairedRow_ne_of_avoid hk hp hB hv.ultra hη
      (V.eventually_mono (V.eventually_and hvz hf) fun _ hi => hi.1.2 _ hi.2)
    exact lt_of_le_of_ne ((min_eq_left hl.le) ▸ hlow V hv f hd' η hη) hne''.symm
  have hn : U.Eventually fun i => (i,h i+1) ∉ B τ :=
    (hu.ultra.eventually_or_eventually_not (fun i => (i,h i+1) ∈ B τ)).resolve_left
      (fun hm => hl.not_ge (pairedRow_le_of_generator hk hp hB hu.ultra ht hm))
  obtain ⟨g,hg,hz⟩ := divergent_last_fibre (D := fun i n => (i,n+1) ∉ B τ)
    (U.eventually_mono htrap.enter fun i hi => by
      obtain ⟨m,hm⟩ := hi
      exact ⟨m,fun n hn' hc => hc (hm n hn')⟩) hn hd
  refine ⟨U,g,_,hu,hz,hg,?_⟩
  intro V hv hvz hvg ρ hr
  have hne'' := pairedRow_ne_of_avoid hk hp hB hv.ultra hr
    (V.eventually_mono hvz fun _ hi => hi.1)
  refine Or.inr ⟨lt_of_le_of_ne ((min_eq_right hl.le) ▸ hlow V hv g hvg ρ hr)
    hne''.symm,?_⟩
  intro f hf
  have hd' := hvg.mono_eventually (h := f) (V.eventually_mono hf fun _ hi => hi.le)
  obtain ⟨η,_,hη⟩ := ultra_tcf_indexed (a := pairedRow k f)
    (fun i => rowArray_regular hk (i,f i+1)) hv.ultra
  have hb : η ≤ τ := pairedRow_le_of_generator hk hp hB hv.ultra hη
    (V.eventually_mono (V.eventually_and hvz hf) fun _ hi => not_not.mp (hi.1.2 _ hi.2))
  exact (le_antisymm hb ((min_eq_right hl.le) ▸ hlow V hv f hd' η hη)) ▸ hη


end InfinitaryCombinatorics.PCF

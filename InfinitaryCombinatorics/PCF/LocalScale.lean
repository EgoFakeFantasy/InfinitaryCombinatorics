import InfinitaryCombinatorics.PCF.Progressive

/-! Local forms of the fundamental theorem. A set lies in J_{≤θ} precisely
when the product over it has a pointwise strict scale modulo J_{<θ}.
On J_{<θ}-small sets this is vacuous. See Sh:580, Theorem 8.7. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}} {J : Ideal I}

def Carries (a : I → Cardinal.{u}) (J : Ideal I) (θ : Cardinal.{u}) (S : Set I) :=
  Nonempty (PointwiseStrictScale (frame a (J.localize S.Mem)) (length θ))

theorem Carries.subset {S T : Set I} (hs : Carries a J θ S) (ht : T ⊆ S) :
    Carries a J θ T := by
  obtain ⟨s⟩ := hs
  exact ⟨s.withLargerIdeal _ fun _ h => J.subset_small h fun _ hi => ⟨hi.1, ht hi.2⟩⟩

attribute [local implicit_reducible] frame in
theorem Carries.union {S T : Set I} (hs : Carries a J θ S) (ht : Carries a J θ T) :
    Carries a J θ (S ∪ T) := by
  classical
  obtain ⟨s⟩ := hs
  obtain ⟨t⟩ := ht
  let d (α : Point θ) : Section a := fun i => if i ∈ S then s.seq α i else t.seq α i
  refine ⟨⟨d, ?_, ?_⟩⟩
  · intro x y hxy
    apply J.subset_small (J.union_small (s.increasing hxy) (t.increasing hxy))
    intro i hi
    by_cases h : i ∈ S
    · exact Or.inl ⟨by simpa only [d, if_pos h] using! hi.1, h⟩
    · exact Or.inr ⟨by simpa only [d, if_neg h] using! hi.1, Or.resolve_left hi.2 h⟩
  · intro f
    obtain ⟨x, hx⟩ := s.cofinal f
    obtain ⟨y, hy⟩ := t.cofinal f
    let z := max (show Point θ from x) (show Point θ from y)
    have lift {A : Set I} (w : PointwiseStrictScale (frame a (J.localize A.Mem)) (length θ))
        (v : Point θ) (hv : (frame a (J.localize A.Mem)).eventuallyLe f (w.seq v))
        (hle : v ≤ z) : (frame a (J.localize A.Mem)).eventuallyLe f (w.seq z) := by
      rcases hle.eq_or_lt with rfl | h
      · exact hv
      exact (frame a (J.localize A.Mem)).eventuallyLe_trans hv
        ((J.localize A.Mem).eventually_mono (w.increasing h) fun _ hi => hi.1)
    refine ⟨z, J.subset_small (J.union_small (lift s x hx (le_max_left _ _))
      (lift t y hy (le_max_right _ _))) ?_⟩
    intro i hi
    by_cases h : i ∈ S
    · exact Or.inl ⟨by simpa only [d, if_pos h] using! hi.1, h⟩
    · exact Or.inr ⟨by simpa only [d, if_neg h] using! hi.1, Or.resolve_left hi.2 h⟩

variable (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
include hr hp

theorem progressive_maximum [Nonempty I] :
    ∃ μ, Possible a μ ∧ ∀ θ, Possible a θ → θ ≤ μ :=
  maximum_of_directed hr (progressive_directed hr hp)

/-- Each witnessing ultrafilter concentrates on a support carrying
a scale already modulo the threshold ideal. -/
theorem ultra_support {U : Ideal I} (hu : U.IsUltrafilterDual) (hθ : θ.IsRegular)
    (ht : HasTrueCofinality (frame a U) (length θ)) :
    ∃ S : Set I, ¬ U.Small S.Mem ∧ Carries a (belowIdeal a θ) θ S := by
  obtain ⟨i, hi⟩ := Possible.lower (a := a) (κ := θ) ⟨hθ, U, hu, ht⟩ hr
  have hg := (hp i).trans_le hi
  obtain ⟨s⟩ := ht.hasScaleWitness
  rcases (Order.succ_le_of_lt hg).eq_or_lt with he | hs
  · refine ⟨{j | a j = θ}, ?_, diagonal_support hr hθ hg _⟩
    intro h
    obtain ⟨g, hg'⟩ := bound_off_fiber hr hp he (mk_length_level θ) h s.seq
    exact not_cofinal_of_bound hu s.cofinal (g := g) hg'
  obtain ⟨d⟩ := pointwiseStrictDominatingSequence_of_directedBelow hθ
    (progressive_directed hr hp θ) s.seq
  obtain ⟨g, hb⟩ := scale_supports hr hp hθ hs d.seq
    (J := belowIdeal a θ) (fun {_ _} hxy => d.increasing hxy)
  obtain ⟨α, ha⟩ := s.cofinal g
  have hle := positive_threshold a hu ht le_rfl
  have hd : (frame a U).eventuallyLe (s.seq α) (d.seq α) :=
    U.eventually_mono (hle _ (d.dominates α)) fun _ hi => hi.1
  exact ⟨{i | g i ≤ d.seq α i}, fun h => hu.not_small_and_compl_small _
    ⟨h, (frame a U).eventuallyLe_trans ha hd⟩, hb α⟩

theorem carries_iff (hθ : θ.IsRegular) (S : Set I) :
    Carries a (belowIdeal a θ) θ S ↔ (belowIdeal a (Order.succ θ)).Small S.Mem := by
  refine ⟨fun ⟨s⟩ => small_of_local_scale hθ (X := S) s, fun hs => ?_⟩
  let J := belowIdeal a θ
  have triv (T : Set I) (h : J.Small T.Mem) : Carries a J θ T := by
    let g : Section a := fun i => Ordinal.ToType.mk ⟨0, (hr i).ord_pos⟩
    exact ⟨⟨fun _ => g, fun {_ _} _ => J.subset_small h fun _ hi => hi.2,
      fun _ => ⟨Ordinal.ToType.mk ⟨0, hθ.ord_pos⟩, J.subset_small h fun _ hi => hi.2⟩⟩⟩
  let K : Ideal I := {
    Small := fun T => Carries a J θ {i | T i}
    empty_small := triv ∅ J.empty_small
    subset_small := fun h hsub => h.subset hsub
    union_small := fun h k => h.union k }
  by_contra hn
  obtain ⟨U, hu, hk, hS⟩ := (SetIdeal.positive_iff_ultra K S).mp hn
  obtain ⟨μ, hm, ht⟩ := ultra_tcf_indexed hr hu
  have hl := Order.lt_succ_iff.mp ((cofBelow_iff a ht _).mp
    (hs U hu (fun h => hu.not_small_and_compl_small S.Mem ⟨h, hS⟩)))
  obtain ⟨T, hnT, hc⟩ := ultra_support hr hp hu hm ht
  apply hnT
  apply hk T.Mem
  rcases hl.eq_or_lt with rfl | hlt
  · exact hc
  · obtain ⟨s⟩ := hc
    exact triv T (below_mono a (Order.succ_le_of_lt hlt) _ (small_of_local_scale hm (X := T) s))

theorem progressive_jump : Possible a θ ↔ ∃ S, Jump a S θ := by
  refine ⟨?_, fun ⟨_, h⟩ => h.possible hr⟩
  rintro ⟨hθ, U, hu, ht⟩
  obtain ⟨S, hn, hc⟩ := ultra_support hr hp hu hθ ht
  exact ⟨S, fun hs => hn (positive_threshold a hu ht le_rfl _ hs),
    (carries_iff hr hp hθ S).mp hc⟩

theorem progressive_fundamental [Nonempty I] :
    ∃ μ, Possible a μ ∧ (∀ θ, Possible a θ → θ ≤ μ) ∧
      HasTrueCofinality (frame a (belowIdeal a μ)) (length μ) := by
  obtain ⟨μ, hm, hmax⟩ := progressive_maximum hr hp
  have hs : (belowIdeal a (Order.succ μ)).Small (· ∈ (univ : Set I)) := by
    intro U hu _
    obtain ⟨ν, hv, ht⟩ := ultra_tcf_indexed hr hu
    exact (cofBelow_iff a ht _).mpr (Order.lt_succ_iff.mpr (hmax ν ⟨hv, U, hu, ht⟩))
  obtain ⟨s⟩ := (carries_iff hr hp hm.1 univ).mpr hs
  have hle : Ideal.Le ((belowIdeal a μ).localize (· ∈ (univ : Set I))) (belowIdeal a μ) :=
    fun _ h => (belowIdeal a μ).subset_small h fun _ hi => ⟨hi, trivial⟩
  exact ⟨μ, hm, hmax, tcf_of_scale a hm.1
    ((s.withLargerIdeal _ hle).toScale (threshold_proper a hm le_rfl))⟩

end InfinitaryCombinatorics.PCF

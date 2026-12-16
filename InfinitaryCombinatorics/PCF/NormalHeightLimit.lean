import InfinitaryCombinatorics.PCF.NormalHeight

/-!
# Countable suprema of normal bounds
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- A countable envelope can be tested on just one positive
localization. This does not assert any countable intersection property
for stationary sets. -/
theorem NormalHeight.sup {D : ℕ → Cardinal.{u} → Cardinal.{u}}
    (hD : ∀ n, NormalHeight (D n)) :
    NormalHeight (fun x => ⨆ n, D n x) := by
  refine ⟨fun x => ((hD 0).grows x).trans (le_ciSup Cardinal.bddAbove_of_small 0),?_⟩
  intro δ μ τ k b K hd hu hl hm hk hc hr hb hj hn he hw ht h
  let A (n : ULift.{u} ℕ) := {i | b i ≤ D n.down (k i)}
  have hx : ∃ n, (K.localize (A n)).IsProper := by
    by_contra! hz
    have hs (n) : K.Small (A n) := Classical.byContradiction fun h' =>
      hz n ((K.localize_isProper_iff _).mpr h')
    have hsmall := hn.complete hd hu
      (show #(ULift.{u} ℕ) < δ by simpa only [mk_uLift,mk_nat,lift_aleph0] using hu) A hs
    have hneg : K.Eventually fun i => ∀ n : ULift.{u} ℕ, D n.down (k i) < b i := by
      apply K.subset_small hsmall
      intro i hi
      obtain ⟨n,hn'⟩ := not_forall.mp hi
      exact mem_iUnion.mpr ⟨n,le_of_not_gt hn'⟩
    apply hj.not_eventually_false
    apply K.eventually_mono (K.eventually_and (K.eventually_and hw hneg) (he _ (hu.trans hl)))
    rintro i ⟨⟨hle,hx⟩,hi⟩
    have hlt : (⨆ n : ULift.{u} ℕ, D n.down (k i)) < b i :=
      iSup_lt_of_lt_cof_ord (by simpa only [mk_uLift,mk_nat,lift_aleph0,(hr i).cof_ord] using hi) hx
    apply hlt.not_ge
    refine hle.trans (ciSup_le' fun n => ?_)
    exact le_ciSup (f := fun n : ULift.{u} ℕ => D n.down (k i))
      Cardinal.bddAbove_of_small ⟨n⟩
  obtain ⟨n,hj'⟩ := hx
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have ht' := tcf_of_scale b ht ((s.withLargerIdeal _ (K.le_localize (A n))).toScale hj')
  have hw' : (K.localize (A n)).Eventually fun i => b i ≤ D n.down (k i) :=
    K.subset_small K.empty_small fun _ hi => hi.1 hi.2
  exact ((hD n.down).bound hd hu hl hm hk hc hr hb hj' (hn.localize _)
    (fun ρ hρ => K.le_localize _ _ (he ρ hρ)) hw' ht ht').trans
      (le_ciSup Cardinal.bddAbove_of_small n.down)

end InfinitaryCombinatorics.PCF

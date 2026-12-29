import InfinitaryCombinatorics.MAD.AnalyticSpectrum
import InfinitaryCombinatorics.MAD.BlockMaximality

/-!
# The analytic lower spectrum of a bounded-width extension

For disjoint finite blocks, every analytic ideal below a proper
extension by an almost disjoint family is already below the base ideal.
This holds for arbitrary, finite-to-one and bijective reductions, even
on a positive restriction. Maximality makes the two ideals themselves
strictly different in Katětov order.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal MeasureTheory

variable {C : ℕ → Set ℕ} {A : Set (Set ℕ)} {K : SetIdeal ℕ} {Z : Set ℕ}

theorem ADMod.width_analytic_spectrum_local (ha : ADMod (blockWidth C) A)
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (hz : Positive (generatedMod (blockWidth C) A) Z)
    (an : AnalyticSet K.codes) :
    (Katetov K ((generatedMod (blockWidth C) A).localize (· ∈ Z)) ↔ Katetov K (blockWidth C)) ∧
    (KatetovBlass K ((generatedMod (blockWidth C) A).localize (· ∈ Z)) ↔
      KatetovBlass K (blockWidth C)) ∧
    (CopyBelow K ((generatedMod (blockWidth C) A).localize (· ∈ Z)) ↔
      CopyBelow K (blockWidth C)) := by
  have proper : (blockWidth C).IsProper := fun t =>
    hz (le_generatedMod _ _ _ ((blockWidth C).subset_small t fun _ _ => trivial))
  have hj := blockWidth_admissible proper
  have hl := locallyFinite_of_disjoint disj
  have h := blockWidth_presentation hc hl
  have embed (Y : Set ℕ) (hy : Positive (blockWidth C) Y) :
      ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ KatetovMap (blockWidth C) (blockWidth C) e :=
    blockWidth_embedding hc disj hy
  obtain ⟨ordinary,blass⟩ := ha.analytic_spectrum_local h hj embed hz an
  refine ⟨ordinary,blass,?_,?_⟩
  · rintro ⟨g,m⟩
    obtain ⟨e,_,pull⟩ := ha.pull_analytic_map h hj embed hz an (f := g) m
    obtain ⟨S,_,inf,small⟩ := blockWidth_tall hc hl univ infinite_univ
    exact pull.copyBelow (g.injective.comp e.injective) small inf
  rintro ⟨g,m⟩
  exact ⟨g,fun s hs => (generatedMod (blockWidth C) A).subset_small
    (le_generatedMod _ _ _ (m s hs)) fun _ t => t.1⟩

theorem ADMod.width_analytic_spectrum (ha : ADMod (blockWidth C) A)
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j)))
    (proper : (generatedMod (blockWidth C) A).IsProper)
    (an : AnalyticSet K.codes) :
    (Katetov K (generatedMod (blockWidth C) A) ↔ Katetov K (blockWidth C)) ∧
    (KatetovBlass K (generatedMod (blockWidth C) A) ↔ KatetovBlass K (blockWidth C)) ∧
    (CopyBelow K (generatedMod (blockWidth C) A) ↔ CopyBelow K (blockWidth C)) := by
  let L := generatedMod (blockWidth C) A
  have eq : L.localize (· ∈ (univ : Set ℕ)) = L := PcfProject.Ideal.localize_true _
  have s := ha.width_analytic_spectrum_local hc disj (Z := univ) proper an
  rwa [eq] at s

theorem MaximalMod.width_strict_same_analytic_spectrum
    (hm : MaximalMod (blockWidth C) A) (hi : A.Infinite)
    (hc : ∀ n, (C n).Finite) (disj : Pairwise (fun i j => Disjoint (C i) (C j))) :
    CopyBelow (blockWidth C) (generatedMod (blockWidth C) A) ∧
    ¬ Katetov (generatedMod (blockWidth C) A) (blockWidth C) ∧
    ∀ I : SetIdeal ℕ, AnalyticSet I.codes →
      (Katetov I (generatedMod (blockWidth C) A) ↔ Katetov I (blockWidth C)) ∧
      (KatetovBlass I (generatedMod (blockWidth C) A) ↔ KatetovBlass I (blockWidth C)) ∧
      (CopyBelow I (generatedMod (blockWidth C) A) ↔ CopyBelow I (blockWidth C)) := by
  have proper := hm.1.generatedMod_proper hi
  have hp : (blockWidth C).IsProper := fun h => proper (le_generatedMod _ _ _ h)
  exact ⟨⟨Equiv.refl _,fun _ m => le_generatedMod _ _ _ m⟩,
    hm.not_katetov_blockWidth hc (locallyFinite_of_disjoint disj) hc hp,
    fun _ an => hm.1.width_analytic_spectrum hc disj proper an⟩

/-- The generated ideal itself also fails to be analytic. -/
theorem MaximalMod.not_analytic_width_extension (hm : MaximalMod (blockWidth C) A)
    (hi : A.Infinite) (hc : ∀ n, (C n).Finite)
    (disj : Pairwise (fun i j => Disjoint (C i) (C j))) :
    ¬ AnalyticSet (generatedMod (blockWidth C) A).codes := by
  intro an
  obtain ⟨_,strict,spec⟩ := hm.width_strict_same_analytic_spectrum hi hc disj
  exact strict ((spec _ an).1.mp (.refl _))

/-- Over Fin, the analytic predecessors of any positive restriction of
an ordinary AD ideal are exactly the non-tall analytic ideals. -/
theorem analytic_predecessors_of_ad (ha : ADFamily A) (hz : ¬ InIdeal A Z)
    (hk : Admissible K) (an : AnalyticSet K.codes) :
    (Katetov K ((generatedIdeal A).localize (· ∈ Z)) ↔ ¬ Tall K) ∧
    (KatetovBlass K ((generatedIdeal A).localize (· ∈ Z)) ↔ ¬ Tall K) := by
  let J := PcfProject.Ideal.finiteSet ℕ
  have hj : Admissible J := ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
  have embed (Y) (hy : Positive J Y) :
      ∃ e : ℕ ↪ ℕ, (∀ i, e i ∈ Y) ∧ KatetovMap J J e := by
    let u := (show Y.Infinite from hy).natEmbedding _
    let e : ℕ ↪ ℕ := ⟨fun i => (u i).val,Subtype.val_injective.comp u.injective⟩
    exact ⟨e,fun i => (u i).property,fun s m => show (e ⁻¹' s).Finite from
      (show s.Finite from m).preimage e.injective.injOn⟩
  have pos : Positive (generatedMod (PcfProject.Ideal.finiteSet ℕ) A) Z := by
    rw [generatedMod_fin]
    exact hz
  have spec := ((adMod_fin _).mpr ha).analytic_spectrum_local finiteSet_presentation hj
    embed pos an
  rw [generatedMod_fin] at spec
  exact ⟨spec.1.trans (by rw [tall_iff_not_katetov_fin hk,not_not]),
    spec.2.trans (by rw [tall_iff_not_kb_fin hk,not_not])⟩

end InfinitaryCombinatorics.MADTheory

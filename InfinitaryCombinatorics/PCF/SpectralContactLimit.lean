import InfinitaryCombinatorics.PCF.SpectralCommonContact

/-!
# Uniform pairwise returns below the top

Every positive relation on one pair ultrafilter has many distinct
labels, which return the prescribed cofinality on a small subfamily.
Every label used in this conclusion has a common-support witness to
the chosen number of earlier large demands. The rank of the first
projection is itself strictly below the true maximum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- One proper rank and one pair ultrafilter work for all positive
relations, all generators there, and both the width and the return.
The enumeration may repeat labels. -/
theorem spectral_contact_obstruction
    (hi : ℵ₀ ≤ #I) (hμ : ℵ₀ ≤ μ)
    (hb : ∀ x, Possible a (b x)) (all : ∀ ξ, Possible a ξ → ξ ∈ range b)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : ∀ θ, θ.IsRegular → ∃ ρ < θ, ∀ ν, Possible a ν → ν < θ → ν ≤ ρ)
    (hpre : ∀ χ < μ, (belowIdeal a μ).Small (· ∈ {i | a i ≤ χ}))
    (old : LightBook a {ν | Possible a ν ∧ ν ≤ μ})
    (bad : ¬ HasSpectralSystem a) (P : Set Cardinal.{u}) (pay : #P ≤ lift.{u+1} μ)
    (W : Cardinal.{u} → Set I) (hW : ∀ ν ∈ spectralDebts a μ P, Generates a ν (W ν))
    (n : Cardinal.{u} → ℕ) :
    ∃ ν ∈ spectralDebts a μ P, ∃ Z : Ideal (I × X), Z.IsUltrafilterDual ∧
      HasTrueCofinality (frame a (Z.pushforward Prod.fst)) (length ν) ∧
      ∀ R : Set (I × X), ¬ Z.Small (· ∈ R) → ∀ T, Generates a ν T →
        let D := {x | spectralContact a μ P W n ν {i | (i,x) ∈ R ∧ i ∈ T} (b x)}
        lift.{u+1} μ ≤ #(b '' D) ∧ SmallOn b #I D ν := by
  classical
  have refineW (ρ : Cardinal.{u}) :
      ∃ V, ρ ∈ spectralDebts a μ P →
        (V ⊆ W ρ ∧ Generates a ρ V) ∧ UnsplitSpectrum a V := by
    by_cases p : ρ ∈ spectralDebts a μ P
    · obtain ⟨V,s,g⟩ := (hW ρ p).unsplit_subset hr hp
      exact ⟨V,fun _ => ⟨s,g⟩⟩
    exact ⟨∅,fun q => (p q).elim⟩
  choose V hV using refineW
  obtain ⟨ν,hn,many⟩ := spectral_recurrence hr hp sep hpre old bad P pay V
    (fun ρ p => (hV ρ p).1.2) n
  let Λ := spectralRecurrent a μ P V n ν
  have sub : Λ ⊆ range b := by
    intro x hx
    obtain ⟨U,hu,_,ht⟩ := hx.2.2.2.1
    exact all x ⟨((possible_restrict_iff hr _).mpr hx.2.2.2.1).1,U,hu,ht⟩
  have hν : ∃ T, Generates a ν T := ⟨_,hW ν hn⟩
  obtain ⟨Z,hz,he⟩ := exists_ultrafilterDual_ideal_extending _
    ((spectralContactIdeal.proper_iff hμ hν sub).mpr many)
  have first := spectralContactIdeal.first hr hp he hz
  refine ⟨ν,hn,Z,hz,first,?_⟩
  intro R pos T ht D
  have cont : {x | b x ∈ Λ ∧ OnSupport a {i | (i,x) ∈ R ∧ i ∈ T} (b x)} ⊆ D :=
    fun _ h => spectralRecurrent.contact h.1 hn (fun ρ p => (hV ρ p).1.1)
      (fun ρ p => (hV ρ p).2) h.2
  have large := spectralContactIdeal.width he pos ht
  refine ⟨large.trans (mk_le_mk_of_subset (image_mono cont)),?_⟩
  have pT : ¬ Z.Small (· ∈ {z | z ∈ R ∧ z.1 ∈ T}) := by
    have pr : ¬ Z.Small (· ∈ {z | z.1 ∈ T}) :=
      ultra_generator hr hp ht (hz.pushforward Prod.fst) first
    intro small
    apply pos
    apply Z.subset_small (Z.union_small small ((hz.small_or_compl_small _).resolve_left pr))
    intro z hz'
    exact or_iff_not_imp_right.mpr fun e => ⟨hz',not_not.mp e⟩
  exact (spectralContactIdeal.returns hr hp hi hb hn.1 he pT).mono cont

end InfinitaryCombinatorics.PCF

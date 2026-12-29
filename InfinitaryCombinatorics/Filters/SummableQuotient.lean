import InfinitaryCombinatorics.Filters.SummableSpectrum
import InfinitaryCombinatorics.Filters.Saturation

/-!
# The powerset modulo finite sets inside the summable ideals

We descend the ideal itself to the germ quotient. The rates need not be
equal on equivalent representatives. Inclusion of the resulting families
of small sets is a partial order, while Katětov and Katětov–Blass
reducibility are handled as relations on the original ideals.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Filter Topology
open PcfProject.Ideal (finiteSet)
open scoped NNReal
noncomputable section

/-- The library's powerset quotient specialized to finite error on ℕ. -/
abbrev ModFin := Germ (dual (finiteSet ℕ)) Prop

theorem modFin_le (A B : Set ℕ) :
    classOf (finiteSet ℕ) A ≤ classOf (finiteSet ℕ) B ↔ AlmostSubset A B :=
  classOf_le _ _ _

namespace SummableScale
variable (S : SummableScale)

theorem ideal_eq_of_class_eq {A B : Set ℕ}
    (h : classOf (finiteSet ℕ) A = classOf (finiteSet ℕ) B) :
    summableIdeal (S.code A) = summableIdeal (S.code B) := by
  apply PcfProject.Ideal.ext
  intro p
  exact ⟨S.code_le ((modFin_le _ _).mp h.le) p, S.code_le ((modFin_le _ _).mp h.ge) p⟩

/-- The lift respects equality of germs, with no choice of representatives. -/
def quotientIdeal (x : ModFin) : SetIdeal ℕ :=
  x.liftOn (fun p => summableIdeal (S.code {n | p n})) (by
    intro p q h
    exact S.ideal_eq_of_class_eq (A := {n | p n}) (B := {n | q n}) h.germ_eq)

@[simp] theorem quotientIdeal_classOf (A : Set ℕ) :
    S.quotientIdeal (classOf (finiteSet ℕ) A) = summableIdeal (S.code A) := rfl

theorem quotientIdeal_spec (x : ModFin) :
    (S.quotientIdeal x).IsProper ∧ Tall (S.quotientIdeal x) ∧
      ∃ w : ℕ → ℝ≥0, (∀ k, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
        S.quotientIdeal x = summableIdeal w := by
  obtain ⟨A,rfl⟩ := classOf_surjective (finiteSet ℕ) x
  exact ⟨S.code_proper A,S.code_tall A,S.code A,S.code_positive A,
    S.code_antitone A,S.code_tendsto A,rfl⟩

theorem quotient_le_iff (x y : ModFin) :
    PcfProject.Ideal.Le (S.quotientIdeal x) (S.quotientIdeal y) ↔ x ≤ y := by
  obtain ⟨A,rfl⟩ := classOf_surjective (finiteSet ℕ) x
  obtain ⟨B,rfl⟩ := classOf_surjective (finiteSet ℕ) y
  exact S.le_iff.trans (modFin_le A B).symm

theorem quotient_katetovBlass_iff (x y : ModFin) :
    KatetovBlass (S.quotientIdeal x) (S.quotientIdeal y) ↔ x ≤ y := by
  obtain ⟨A,rfl⟩ := classOf_surjective (finiteSet ℕ) x
  obtain ⟨B,rfl⟩ := classOf_surjective (finiteSet ℕ) y
  exact S.katetovBlass_iff.trans (modFin_le A B).symm

theorem quotient_katetov_iff (x y : ModFin) :
    Katetov (S.quotientIdeal x) (S.quotientIdeal y) ↔ x ≤ y := by
  obtain ⟨A,rfl⟩ := classOf_surjective (finiteSet ℕ) x
  obtain ⟨B,rfl⟩ := classOf_surjective (finiteSet ℕ) y
  exact S.katetov_iff.trans (modFin_le A B).symm

/-- Small sets ordered by inclusion. -/
def inclusionEmbedding : ModFin ↪o Set (Set ℕ) :=
  OrderEmbedding.ofMapLEIff (fun x => {s : Set ℕ | (S.quotientIdeal x).Small (· ∈ s)})
    (by
      intro x y
      rw [← S.quotient_le_iff]
      exact ⟨fun sub p hp => @sub {i | p i} hp,fun h s hs => h (· ∈ s) hs⟩)

theorem quotientIdeal_injective : Function.Injective S.quotientIdeal := by
  intro x y e
  apply S.inclusionEmbedding.injective
  exact congrArg (fun J : SetIdeal ℕ => {s : Set ℕ | J.Small (· ∈ s)}) e

/-- The same map on ideals, with Katětov–Blass comparison. -/
def katetovBlassEmbedding :
    RelEmbedding (α := ModFin) (β := SetIdeal ℕ) (· ≤ ·) KatetovBlass where
  toFun := S.quotientIdeal
  inj' := S.quotientIdeal_injective
  map_rel_iff' := S.quotient_katetovBlass_iff _ _

/-- The same map on ideals, with unrestricted Katětov comparison. -/
def katetovEmbedding :
    RelEmbedding (α := ModFin) (β := SetIdeal ℕ) (· ≤ ·) Katetov where
  toFun := S.quotientIdeal
  inj' := S.quotientIdeal_injective
  map_rel_iff' := S.quotient_katetov_iff _ _

end SummableScale

/-- A single embedding of P(ω)/Fin into the proper tall summable ideals
reflects all three relations. -/
theorem summable_quotient_embedding :
    ∃ e : RelEmbedding (α := ModFin) (β := SetIdeal ℕ) (· ≤ ·) Katetov,
      (∀ x, (e x).IsProper ∧ Tall (e x) ∧
        ∃ w : ℕ → ℝ≥0, (∀ k, 0 < w k) ∧ Antitone w ∧ Tendsto w atTop (𝓝 0) ∧
          e x = summableIdeal w) ∧
      ∀ x y, (PcfProject.Ideal.Le (e x) (e y) ↔ x ≤ y) ∧
        (KatetovBlass (e x) (e y) ↔ x ≤ y) := by
  obtain ⟨S⟩ := SummableScale.nonempty
  exact ⟨S.katetovEmbedding,S.quotientIdeal_spec,
    fun x y => ⟨S.quotient_le_iff x y,S.quotient_katetovBlass_iff x y⟩⟩

end
end InfinitaryCombinatorics.SetIdeal

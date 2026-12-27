import Formalizations.CHBracket.FailureTable

/-!
# Two characterizations of the starting hypothesis

For a κ-model, an internally normal, weakly amenable measure and a
power-set preserving elementary embedding yield each other, at the
same cardinal and with the same source. One subset parameter can
equivalently be replaced by any member of H(κ⁺) together with Vκ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection InternalPower

def ClosedBelow (κ : Cardinal.{0}) (W : World) : Prop :=
  ∀ (i : Stage κ) (f : Iio i → Z), (∀ t, f t ∈ W.U) → seq i f ∈ W.U

def StrongMeasure (κ : Cardinal.{0}) : Prop :=
  ℵ₀ < κ ∧ ∀ A : Z, A ⊆ K κ → ∃ M : KModel κ, A ∈ M.W.U ∧
    ∃ d : ModelMeasure M.W κ, d.Normal

theorem measure_iff_seed (u : ℵ₀ < κ) (M : KModel κ) :
    (∃ d : ModelMeasure M.W κ, d.Normal) ↔ Nonempty (CriticalSeed M.W κ) := by
  constructor
  · rintro ⟨d,h⟩
    let S : Source κ := ⟨u,M.W,M.base,M.wellorders,M.omegaClosed u,d,h⟩
    exact ⟨S.seed⟩
  rintro ⟨e⟩
  exact ⟨e.measure,e.normal⟩

theorem stronglyRamsey_iff_measure : IsStronglyRamsey κ ↔ StrongMeasure κ := by
  constructor
  · rintro ⟨u,g⟩
    refine ⟨u, fun A h => ?_⟩
    obtain ⟨M,a⟩ := g A h
    exact ⟨M.toKModel,a,(measure_iff_seed u _).mpr ⟨M.seed⟩⟩
  rintro ⟨u,g⟩
  refine ⟨u,fun A h => ?_⟩
  obtain ⟨M,a,d⟩ := g A h
  obtain ⟨e⟩ := (measure_iff_seed u M).mp d
  exact ⟨⟨M,e.V,e.e,e.fixed,e.moves,e.preserves⟩,a⟩

/-- Extra properties of the source can be kept throughout the construction. -/
def Supply (κ : Cardinal.{0}) (L : World → Prop) : Prop :=
  κ.IsInaccessible ∧ ∀ a : Z, Light κ a → ∃ S : Source κ,
    S.W.U.card = κ ∧ ZFSet.vonNeumann κ.ord ∈ S.W.U ∧ a ∈ S.W.U ∧ L S.W

theorem sectionNine_iff_supply : SectionNine κ ↔ Supply κ (fun _ => True) := by
  constructor
  · rintro ⟨l,g⟩
    refine ⟨l,fun a h => ?_⟩
    obtain ⟨W,u,o,t,b,r,c,d,n⟩ := g a h
    exact ⟨⟨l.aleph0_lt,W,b,o,c,d,n⟩,u,r,t,trivial⟩
  rintro ⟨l,g⟩
  refine ⟨l,fun a h => ?_⟩
  obtain ⟨S,u,r,t,_⟩ := g a h
  exact ⟨S.W,u,S.orders,t,S.k,r,S.closed,S.d,S.normal⟩

theorem stronglyRamsey_iff_supply : IsStronglyRamsey κ ↔ Supply κ (ClosedBelow κ) := by
  constructor
  · intro h
    have l := inaccessible h
    refine ⟨l,fun a m => ?_⟩
    obtain ⟨A,s,t⟩ := ranked_subset l m
    obtain ⟨C,y⟩ := h.2 A s
    obtain ⟨b,r⟩ := t C.W C.base (Test.rankPair_iff C.toKModel h.1) y
    exact ⟨⟨h.1,C.W,C.base,C.wellorders,C.toKModel.omegaClosed h.1,
      C.seed.measure,C.seed.normal⟩,C.size,r,b,C.closed⟩
  rintro ⟨l,g⟩
  apply stronglyRamsey_iff_measure.mpr
  refine ⟨l.aleph0_lt,fun A h => ?_⟩
  have u := l.aleph0_lt.le
  obtain ⟨S,b,_,a,c⟩ := g A ((light_k u).sub u h)
  exact ⟨⟨S.W,S.orders,b,S.k,c⟩,a,S.d,S.normal⟩

theorem Supply.sectionNine {L : World → Prop} (h : Supply κ L) : SectionNine κ := by
  apply sectionNine_iff_supply.mpr
  refine ⟨h.1,fun a t => ?_⟩
  obtain ⟨S,b,r,m,_⟩ := h.2 a t
  exact ⟨S,b,r,m,trivial⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

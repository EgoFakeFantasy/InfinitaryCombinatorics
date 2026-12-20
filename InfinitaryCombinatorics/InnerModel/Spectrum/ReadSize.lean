import InfinitaryCombinatorics.InnerModel.Spectrum.Native
import InfinitaryCombinatorics.InnerModel.Spectrum.SizeSentence

/-! # Equinumerosity of the actual spectrum and the distinct factors

Both sets of cardinal labels may be presented by small types. Compare
the small presentations, then transport the bijection between the
two native subtypes. No bound on the cardinal of the graph universe
enters the calculation.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products
variable {X : Type u} {A P R F : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {κ : Cardinal.{u}}

include e in
theorem codeEquiv {S : Set Cardinal.{u}}
    (rep : ∀ x, V.mem x A ↔ ∃ τ ∈ S, x = ordinals.val τ.ord) : Nonempty (X ≃ S) := by
  choose label mem eq using fun i => (rep _).mp (e.point i)
  let g (i : X) : S := ⟨label i, mem i⟩
  refine ⟨Equiv.ofBijective g ⟨?_, ?_⟩⟩
  · intro i j h
    have same : label i = label j := congrArg Subtype.val h
    exact e.inj ((eq i).trans (by rw [same, ← eq j]))
  intro t
  obtain ⟨i, h⟩ := (e.mem _).mp ((rep _).mpr ⟨t.val, t.property, rfl⟩)
  exact ⟨i, Subtype.ext (ord_injective (ordinals.injective ((eq i).symm.trans h.symm)))⟩

theorem size_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (sp : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F)
    (mem : ∀ t, V.mem t P ↔ On (pairs zf) (ordinals.val Ordinal.omega0) A F A t)
    (ran : V.IsRangeOf (pairs zf) R (labelCode e a)) :
    V.Equinumerous (pairs zf) P R ↔ #{ν // Possible a ν} = #(range a) := by
  obtain ⟨Y, ⟨p⟩⟩ := present P
  obtain ⟨Z, ⟨r⟩⟩ := present R
  obtain ⟨spec⟩ := codeEquiv p (S := {ν | Possible a ν}) (by
    intro t
    rw [mem t]
    constructor
    · intro h
      obtain ⟨τ, rfl⟩ := initial h.1.1
      exact ⟨τ, (possible_iff e hr below sp).mp h, rfl⟩
    rintro ⟨τ, ht, rfl⟩
    exact (possible_iff e hr below sp).mpr ht)
  obtain ⟨labs⟩ := codeEquiv r (S := range a) (by
    intro t
    rw [ran t]
    constructor
    · rintro ⟨x, xt⟩
      obtain ⟨i, _, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xt
      exact ⟨_, mem_range_self i, rfl⟩
    rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, labelEntry e a i⟩)
  rw [p.equinumerous_iff r, Cardinal.eq, Cardinal.eq]
  exact ⟨fun ⟨f⟩ => ⟨spec.symm.trans (f.trans labs)⟩,
    fun ⟨g⟩ => ⟨spec.trans (g.trans labs.symm)⟩⟩

theorem pcf_native_iff :
    V.{u}.SatisfiesSentence pcfConjecture ↔
      ∀ (I : Type u) (b : I → Cardinal.{u}),
        (∀ i, (b i).IsRegular) → (∀ i, #I < b i) →
          #{ν // Possible b ν} = #(range b) := by
  rw [size_iff_models zf]
  constructor
  · intro h X b hr hp
    obtain ⟨e⟩ := presentType X
    obtain ⟨κ, below⟩ := bound b
    obtain ⟨F, sp⟩ := spaceExists sg_project_zfc (ordinals.val κ.ord)
      (ordinals.val (#X).ord) (labelCode e b)
    obtain ⟨P, R, mem, ran, eq⟩ := h _ _ _ _ _ ordinals.omega (ordinals.ordinal _)
      (labels_of_regular e hr below) ((progressive_iff e).mpr hp) sp
    exact (size_iff e hr below sp mem ran).mp eq
  intro h w K B b F hw ord lab prog space
  obtain rfl := hw.eq_l zf.1 ordinals.omega
  obtain ⟨Y, ⟨e⟩⟩ := present B
  obtain ⟨κ, c, hr, below, hp, rfl, sp⟩ := presentProduct e ord lab prog space
  obtain ⟨P, mem⟩ := collectSpectrum sg_project_zfc (ordinals.val Ordinal.omega0) space
  obtain ⟨R, ran⟩ := ZF.exists_range_of_setFunction zf (pairs zf) lab.1.1 lab.1.2.1
  exact ⟨P, R, mem, ran, (size_iff e hr below sp mem ran).mpr (h Y c hr hp)⟩

theorem measurableOfCounterexample (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #X < a i)
    (bad : #{ν // Possible a ν} ≠ #(range a)) : HasInnerMeasurable.{u} :=
  hasInnerMeasurable_iff.mpr ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc pcf_failure_derives)
    ((negated_iff _).mpr fun h => bad (pcf_native_iff.mp h X a hr hp)))

end InfinitaryCombinatorics.DoddJensen.Spectrum

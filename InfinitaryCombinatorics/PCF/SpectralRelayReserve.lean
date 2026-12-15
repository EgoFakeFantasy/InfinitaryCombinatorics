import InfinitaryCombinatorics.PCF.SpectralRelayRanks

/-!
# A reserve is preserved by a light relay

The proof only asks for the global rank bound once, when the
original-product table must be produced.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

theorem SpectralReserve.relay (old : SpectralReserve a (range b))
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (inj : Function.Injective b)
    (ok : ∀ y, Possible a (d y)) (h : SpectralRelay a b d C)
    (light : LightIncidence b C) : SpectralReserve a (range d) := by
  classical
  have sep : SeparatedRanks b := by
    intro θ ht
    obtain ⟨ρ,lo,cap⟩ := old.1 θ ht
    exact ⟨ρ,lo,fun x => cap _ (mem_range_self x)⟩
  constructor
  · intro θ ht
    obtain ⟨ρ,lo,cap⟩ := h.separated hr hp inj sep light ok θ ht
    refine ⟨ρ,lo,?_⟩
    rintro _ ⟨y,rfl⟩
    exact cap y
  intro sp
  obtain ⟨_,G,gen,tr⟩ := old.2 sp
  let q (x : X) : range b := ⟨b x,mem_range_self x⟩
  have t : SpectralTransfer a b (G ∘ q) := by
    intro U p
    exact tr U (q ∘ p)
  obtain ⟨B,hB,tb⟩ := h.transfer hr hp hi inj light (fun x => gen (q x)) t ok sp
  choose p eq using fun y : range d => y.property
  have e : d ∘ p = Subtype.val := funext eq
  refine ⟨?_,B ∘ p,fun z => ?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ok y
  · exact (eq z) ▸ hB (p z)
  intro U f η ν hu hc ht he
  exact tb U (p ∘ f) η ν hu hc (by rw [← Function.comp_assoc,e]; exact ht) he

/-- Use the same-label trace condition in any family, with no
hypothesis on the number of sets in the ambient spectrum. -/
def LabelRelay (a : I → Cardinal.{u}) (D Λ : Set Cardinal.{u}) : Prop :=
  ∃ E : Cardinal.{u} → Cardinal.{u} → Prop,
    (∀ ν ∈ Λ, ∀ S, OnSupport a S ν → ∃ θ ∈ D, E θ ν ∧ OnSupport a S θ) ∧
      ∀ θ ∈ D, #{ν // ν ∈ Λ ∧ E θ ν} < lift.{u+1} θ

/-- An injective indexing of an arbitrary part of the spectrum. -/
theorem possible_list [Nonempty I] (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (ok : ∀ ν ∈ Λ, Possible a ν) :
    ∃ (X : Type u) (b : X → Cardinal.{u}), Function.Injective b ∧ range b = Λ := by
  classical
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr hp
  choose t ht using fun z : Λ => (hk _).mp (ok _ z.property)
  let X := range t
  let b (x : X) := k x.val
  refine ⟨X,b,?_,?_⟩
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    have eq : x = y := Subtype.ext ((ht x).symm.trans (e.trans (ht y)))
    exact Subtype.ext (congrArg t eq)
  ext ν
  constructor
  · rintro ⟨⟨_,z,rfl⟩,rfl⟩
    change k (t z) ∈ Λ
    rw [ht]
    exact z.property
  exact fun h => ⟨⟨t ⟨ν,h⟩,mem_range_self _⟩,ht _⟩

end InfinitaryCombinatorics.PCF

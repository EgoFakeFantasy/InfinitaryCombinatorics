import Formalizations.UniversalNull.CategoryEvent

/-! Extend prescribed pointwise open-set constraints to one Boolean
state on the category algebra. The map producing the constraints need
not preserve meagre sets or send a generic point to a generic point. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Y] [BorelSpace Z]
    [BaireSpace X] [BaireSpace Y] [BaireSpace Z]


variable {A : Type u} [CompleteBooleanAlgebra A] {ι : Type u}

theorem open_demands (v : ι → A) (S : ι → Set X) (unit : ∃ i, v i = ⊤)
    (pos : ∀ i, v i ≠ ⊥ → (S i).Nonempty)
    (meet : ∀ i j, ∃ k, v i ⊓ v j ≤ v k ∧ S k ⊆ S i ∩ S j) :
    ∃ θ : BoundedLatticeHom (CatBA X) A, ∀ i {U : Set X} (h : IsOpen U),
      S i ⊆ U → v i ≤ θ (region h) := by
  let D := {p : ι × Set X // IsOpen p.2 ∧ S p.1 ⊆ p.2}
  let z (p : D) : CatBA X := region p.property.1
  let r (p : D) := v p.val.1
  obtain ⟨i,e⟩ := unit
  obtain ⟨θ,h⟩ := extend_demands z r
    ⟨⟨(i,univ),isOpen_univ,subset_univ _⟩,e⟩ (by
      intro p b
      by_contra no
      exact (region_ne p.property.1).mpr ((pos _ no).mono p.property.2) b) (by
      intro p q
      obtain ⟨k,l,m⟩ := meet p.val.1 q.val.1
      exact ⟨⟨(k,p.val.2 ∩ q.val.2),p.property.1.inter q.property.1,
        m.trans (inter_subset_inter p.property.2 q.property.2)⟩,le_rfl,l⟩)
  exact ⟨θ,fun j U hU l => h ⟨(j,U),hU,l⟩⟩

theorem open_substitute (w : Y → X) :
    ∃ θ : BoundedLatticeHom (CatBA X) (CatBA Y),
      ∀ {U : Set X} {V : Set Y} (h : IsOpen U) (k : IsOpen V),
        (∀ y ∈ V, w y ∈ U) → region k ≤ θ (region h) := by
  let O := {V : Set Y // IsOpen V}
  obtain ⟨θ,e⟩ := open_demands (fun v : O => region v.property)
    (fun v => w '' v.val) ⟨⟨univ,isOpen_univ⟩,rfl⟩
    (fun v n => ((region_ne v.property).mp n).image w) (by
      intro p q
      exact ⟨⟨p.val ∩ q.val,p.property.inter q.property⟩,le_rfl,
        image_inter_subset w p.val q.val⟩)
  exact ⟨θ,fun {U V} h k t => e ⟨V,k⟩ h (image_subset_iff.mpr fun {y} => t y)⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

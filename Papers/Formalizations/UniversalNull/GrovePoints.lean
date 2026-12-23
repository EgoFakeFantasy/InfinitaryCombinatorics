import Formalizations.UniversalNull.GroveLocal

/-! Stone points specializing to a matching pair and to its installed
forest. No simultaneous genericity requirement on the pair is used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

open Birth
variable {F : Type} [Fintype F] {ν : Measure Input} {c : F → Cell}
    (s : Installed (Point T) ν c)

section
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [BaireSpace X]

def AtCat (x : X) (w : Point (CatBA X)) :=
  ∀ {U : Set X} (h : IsOpen U), x ∈ U → w (region h)

theorem AtCat.clopen {x : X} {w : Point (CatBA X)} (g : AtCat x w)
    {U : Set X} (h : IsClopen U) : w (region h.2) ↔ x ∈ U := by
  refine ⟨fun hw => ?_,g h.2⟩
  by_contra no
  have hc : w ((region h.2)ᶜ) := g h.1.isOpen_compl no
  rw [map_compl'] at hc
  exact hc hw

theorem AtCat.eval {x : X} {w : Point (CatBA X)} (g : AtCat x w)
    (P : Reading (readBack (catIso X))) (m : X → ℝ≥0∞)
    (h : ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, m y = m x) : P.value m w = m x := by
  obtain ⟨U,hu,a,b⟩ := h
  exact value_of_mem P hu.measurableSet (g hu a) b

end

theorem pair_specialize (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root) :
    ∃ w : Point (pinnedGrove f F),
      AtCat x (stonePull (groveCol f hi F).left.toBoundedLatticeHom w) ∧
      AtCat z (stonePull (groveCol f hi F).right.toBoundedLatticeHom w) := by
  let P := {U : Set (Grove f) // IsOpen U ∧ x ∈ U} ×
    {V : Set (FibrePoint f F) // IsOpen V ∧ z ∈ V}
  let v (p : P) := (groveCol f hi F).left (region p.1.property.1) ⊓
    (groveCol f hi F).right (region p.2.property.1)
  obtain ⟨w,h⟩ := extend_demands v (fun _ => (⊤ : Prop))
    ⟨(⟨univ,isOpen_univ,mem_univ _⟩,⟨univ,isOpen_univ,mem_univ _⟩),rfl⟩ (by
      intro p n
      exact ((grove_rectangle f hi p.1.property.1 p.2.property.1).mpr
        ⟨x,p.1.property.2,z,p.2.property.2,e⟩ n).elim) (by
      intro p q
      refine ⟨(⟨_,p.1.property.1.inter q.1.property.1,p.1.property.2,q.1.property.2⟩,
        ⟨_,p.2.property.1.inter q.2.property.1,p.2.property.2,q.2.property.2⟩),?_,le_top⟩
      dsimp only [v]
      rw [region_inter p.1.property.1 q.1.property.1,region_inter p.2.property.1 q.2.property.1,
        InfHomClass.map_inf,InfHomClass.map_inf]
      exact le_of_eq (inf_inf_inf_comm _ _ _ _))
  refine ⟨w,?_,?_⟩
  · intro U hU a
    exact (trace_le _ _).mpr inf_le_left
      (h (⟨U,hU,a⟩,⟨univ,isOpen_univ,mem_univ _⟩) trivial)
  intro V hV a
  exact (trace_le _ _).mpr inf_le_right
    (h (⟨univ,isOpen_univ,mem_univ _⟩,⟨V,hV,a⟩) trivial)

theorem Arranges.specialize {θ : BoundedLatticeHom (GroveBA f) (pinnedGrove f F)}
    (h : Arranges f hi s θ) (x : Grove f) (z : FibrePoint f F) (e : x.root = z.root)
    (w : Point (pinnedGrove f F))
    (a : AtCat x (stonePull (groveCol f hi F).left.toBoundedLatticeHom w))
    (b : AtCat z (stonePull (groveCol f hi F).right.toBoundedLatticeHom w)) :
    AtCat (arranged f s x z e) (stonePull θ w) := by
  intro W hW hw
  obtain ⟨U,V,hU,hV,hx,hz,l⟩ := arranged_open f s x z e hW hw
  refine (trace_le _ _).mpr (h hU hV hW l) (show w ∈ traceSet _ from ?_)
  rw [trace_inf]
  exact ⟨a hU hx,b hV hz⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

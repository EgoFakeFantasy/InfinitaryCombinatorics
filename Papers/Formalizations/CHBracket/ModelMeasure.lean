import Formalizations.CHBracket.InternalRows
import Formalizations.CHBracket.CountableWorld

/-!
# Weakly amenable measures on the subsets belonging to a transitive model

The positive sets are explicitly restricted to sets in the model.
Completeness and weak amenability are stated for actual graphs of
sequences of subsets. No external completeness assumption is made.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

def seriesCode (v : Stage κ → Set (Stage κ)) : Z :=
  ZFSet.range fun i => ZFSet.pair (idx i) (subsetCode (v i))

structure ModelMeasure (W : World) (κ : Cardinal.{0}) where
  large : Set (Set (Stage κ))
  internal : ∀ A ∈ large, subsetCode A ∈ W.U
  proper : ∅ ∉ large
  total : Set.univ ∈ large
  mono : ∀ A ∈ large, ∀ B, subsetCode B ∈ W.U → A ⊆ B → B ∈ large
  inter : ∀ A ∈ large, ∀ B ∈ large, A ∩ B ∈ large
  ultra : ∀ A, subsetCode A ∈ W.U → A ∈ large ∨ Aᶜ ∈ large
  free : ∀ i, {i} ∉ large
  complete : ∀ (k : Stage κ) (v : Iio k → Set (Stage κ)),
    seq k (subsetCode ∘ v) ∈ W.U → (∀ i, v i ∈ large) → (⋂ i, v i) ∈ large
  amenable : ∀ v, seriesCode v ∈ W.U → subsetCode {i | v i ∈ large} ∈ W.U

namespace ModelMeasure
variable {W : World} (m : ModelMeasure W κ)

/-- Normality can be imposed in addition. Only internal sequences occur here. -/
def Normal : Prop :=
  ∀ v, seriesCode v ∈ W.U → (∀ i, v i ∈ m.large) →
    {j | ∀ i < j, j ∈ v i} ∈ m.large

def U : Filter (Stage κ) where
  sets := {s | ∃ A ∈ m.large, A ⊆ s}
  univ_sets := ⟨_,m.total,Subset.rfl⟩
  sets_of_superset := by
    rintro _ _ ⟨A,a,t⟩ h
    exact ⟨A,a,t.trans h⟩
  inter_sets := by
    rintro _ _ ⟨A,a,t⟩ ⟨B,b,u⟩
    exact ⟨_,m.inter A a B b,inter_subset_inter t u⟩

instance neBot : m.U.NeBot := by
  constructor
  intro h
  have u : ∅ ∈ m.U := by rw [h];simp
  obtain ⟨A,a,b⟩ := (show ∃ A ∈ m.large, A ⊆ ∅ from u)
  exact m.proper (subset_empty_iff.mp b ▸ a)

theorem measure_iff (A : Set (Stage κ)) (h : subsetCode A ∈ W.U) :
    A ∈ m.U ↔ A ∈ m.large :=
  ⟨fun ⟨_,e,s⟩ => m.mono _ e _ h s,fun t => ⟨A,t,Subset.rfl⟩⟩

theorem inside (P : Stage κ → Prop) (a : ∀ᶠ i in m.U, P i) :
    ∃ A ∈ W.U, (∀ᶠ i in m.U, idx i ∈ A) ∧ ∀ i, idx i ∈ A → P i := by
  obtain ⟨B,hB,u⟩ := (show ∃ B ∈ m.large, B ⊆ {i | P i} from a)
  exact ⟨_,m.internal B hB,⟨B,hB,fun _ e => mem_code.mpr e⟩,fun _ e => u (mem_code.mp e)⟩

theorem nonprincipal (base : K κ ∈ W.U) (i : Stage κ) : ∀ᶠ j in m.U, j ≠ i := by
  have h : subsetCode {i} ∈ W.U := World.section_of base (.eq 0 1) ![idx i]
    (by intro k;fin_cases k;exact World.down base (entry i)) _ (fun _ => idx_inj.eq_iff)
  exact ⟨_,(m.ultra _ h).resolve_left (m.free i),fun _ u => u⟩

theorem decision (A : Z) (h : A ∈ W.U) (s : A ⊆ K κ) :
    (∀ᶠ i in m.U, idx i ∈ A) ∨ ∀ᶠ i in m.U, idx i ∉ A := by
  let B := {i : Stage κ | idx i ∈ A}
  have eq : subsetCode B = A := by
    apply ZFSet.ext
    intro x
    constructor
    · intro t
      obtain ⟨i,rfl⟩ := entries.mp (code_subset _ t)
      exact mem_code.mp t
    intro t
    obtain ⟨i,rfl⟩ := entries.mp (s t)
    exact mem_code.mpr t
  rcases m.ultra B (eq.symm ▸ h) with l|r
  · exact .inl ⟨_,l,Subset.rfl⟩
  exact .inr ⟨_,r,Subset.rfl⟩

end ModelMeasure

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

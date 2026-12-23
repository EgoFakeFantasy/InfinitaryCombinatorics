import Formalizations.UniversalNull.OriginalTags

/-! Supplies of fresh tags from cofinality alone. No cardinal
arithmetic beyond the bound on the size of a small diagram enters
the individual extension steps. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]

theorem bound_small (large : 𝔠 < Order.cof Ω) {S : Set Ω} (h : #S ≤ 𝔠) :
    ∃ x, ∀ y ∈ S, y < x :=
  not_isCofinal_iff.mp (fun k => large.not_ge ((Order.cof_le k).trans h))

theorem room_of_cof (large : 𝔠 < Order.cof Ω) : Room Ω := by
  intro S h X k
  obtain ⟨x,b⟩ := bound_small large h
  have t : Order.cof Ω ≤ #(Set.Ici x) :=
    Order.cof_le (fun y => ⟨max x y,le_max_left _ _,le_max_right _ _⟩)
  obtain ⟨f⟩ := (show Nonempty (X ↪ Set.Ici x) from k.trans (large.le.trans t))
  exact ⟨⟨fun z => (f z).val,fun _ _ e => f.injective (Subtype.ext e)⟩,
    fun y m z => (b y m).trans_le (f z).property⟩

theorem TagBook.fresh_mark (large : 𝔠 < Order.cof Ω) (b : TagBook Ω Q)
    (a : I → Ω) (k : #I ≤ 𝔠) (β : Ω) :
    ∃ δ, β < δ ∧ (∀ j, a j < δ) ∧ ∀ i ∈ b.dom, i < δ := by
  have y : #({β} : Set Ω) ≤ 𝔠 := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum
  obtain ⟨δ,t⟩ := bound_small large (small_union y (small_union
    (show #(range a) ≤ 𝔠 from mk_range_le.trans k) b.small))
  exact ⟨δ,t β (Or.inl rfl),fun j => t _ (Or.inr (Or.inl (mem_range_self j))),
    fun j h => t _ (Or.inr (Or.inr h))⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

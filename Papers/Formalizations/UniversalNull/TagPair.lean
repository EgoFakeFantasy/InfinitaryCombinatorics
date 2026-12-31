import Formalizations.UniversalNull.TagSupply

/-! Two partially named diagrams into one algebra. Check low values
on one side and on the fresh tags of the other. -/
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

variable {a : I → Ω} {b : TagBook Ω Q'} {c : TagBook Ω Q''}
    {w : Endpoint Q' Q} {v : Endpoint Q'' Q}

theorem TagBook.pair (g : D.Good) (k : #I ≤ 𝔠) (r : Room Ω)
    (left : (b.up w).Sound D a)
    (right : ∀ t ∈ c.dom, t ∉ b.dom → ∀ i p, t < a i → v.map (c.val t) ∈ D.Low i p)
    (eq : ∀ t ∈ b.dom, t ∈ c.dom → w.map (b.val t) = v.map (c.val t)) :
    ∃ d : TagBook Ω Q, d.Full ∧ d.Sound D a ∧ b.Maps d w ∧ c.Maps d v := by
  have j := TagBook.merge_left (b.up w) (c.up v)
  have l : (c.up v).Maps ((b.up w).merge (c.up v)) (Endpoint.ident _) :=
    TagBook.merge_right eq
  have m : ((b.up w).merge (c.up v)).Sound D a := by
    intro t h i p e
    by_cases z : t ∈ b.dom
    · rw [(j t z).2]
      exact left t z i p e
    have y : t ∈ c.dom := (show t ∈ b.dom ∨ t ∈ c.dom from h).resolve_left z
    rw [(l t y).2]
    exact right t y z i p e
  obtain ⟨d,h,t,q⟩ := m.fill r k g.size
  exact ⟨d,h,t,((TagBook.Maps.up b w).trans j).trans q,((TagBook.Maps.up c v).trans l).trans q⟩

theorem small_sum {J : Type u} (a : #I ≤ 𝔠) (b : #J ≤ 𝔠) : #(I ⊕ J) ≤ 𝔠 := by
  rw [mk_sum,lift_id,lift_id]
  exact (add_le_add a b).trans_eq (Cardinal.add_eq_self aleph0_le_continuum)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

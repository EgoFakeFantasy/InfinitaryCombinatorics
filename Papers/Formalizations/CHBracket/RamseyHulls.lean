import Formalizations.CHBracket.RamseyOperations
import Formalizations.CHBracket.RamseyTrace
import Formalizations.CHBracket.RamseyChoice

/-!
# Hull construction from internally measured graphs

The forcing argument only needs graph parameters. Countable closure
handles the operations of countable arity. Only the rows of one
internal table can be intersected in larger families.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}
namespace Measured

def build (C : Measured κ) (h : κ.IsInaccessible) (s : C.Prepared h)
    (t : ∃ f ∈ C.S, ∀ i, i < f i) : Hull κ where
  inaccessible := h
  U := C.U
  proper := C.proper
  free := C.free
  high := C.high
  countMeet := C.countMeet h.aleph0_lt
  boundedValue := C.boundedValue
  rowMeet := fun a => s.rowMeet a
  S := C.S
  ident := C.ident
  const_mem := C.const
  compose := C.compose
  pair := s.pair
  left := s.left
  right := s.right
  less := C.less
  same := C.same
  later := t
  chooseRow _ a := s.chooseRow a
  trace _ a := s.trace a

end Measured

def MeasuredGraphs (κ : Cardinal.{0}) : Prop :=
  ∀ {Y : Type}, #Y ≤ κ → ∀ f : Y → Stage κ → Stage κ,
    ∃ C : Measured κ, ∀ y, graph (f y) ∈ C.W.U

theorem buildFromGraphs (h : κ.IsInaccessible) (models : MeasuredGraphs κ) (D : Set (Operation κ)) (size : #D ≤ κ) :
    ∃ M : Hull κ, ∀ d ∈ D, M.Supports d := by
  let := noMax h.aleph0_lt
  choose later hl using fun i : Stage κ => exists_gt i
  obtain ⟨b,onto⟩ := tuples h
  let Y := (Option Bool ⊕ ℕ) ⊕ D
  have small : #Y ≤ κ := by
    have l : #(Option Bool ⊕ ℕ) ≤ κ := mk_le_aleph0.trans h.aleph0_lt.le
    dsimp only [Y]
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add l size).trans_eq (add_eq_self h.aleph0_lt.le)
  let request : Y → Stage κ → Stage κ
    | .inl (.inl none) => later
    | .inl (.inl (some false)) => Measured.firstCoord h
    | .inl (.inl (some true)) => Measured.secondCoord h
    | .inl (.inr n) => fun i => b i n
    | .inr d => fun i => d.val (b i)
  obtain ⟨C,g⟩ := models small request
  have prep : C.Prepared h := ⟨g (.inl (.inl (some false))),g (.inl (.inl (some true)))⟩
  refine ⟨C.build h prep ⟨later,g (.inl (.inl none)),hl⟩,fun d hd => ?_⟩
  exact C.apply_operation h.aleph0_lt onto (fun n => g (.inl (.inr n))) d (g (.inr ⟨d,hd⟩))

theorem strongGraphs (h : IsStronglyRamsey κ) : MeasuredGraphs κ := by
  intro Y size f
  obtain ⟨C,a⟩ := graphs h size f
  exact ⟨C.measured,a⟩

theorem MeasuredGraphs.hasHulls (m : MeasuredGraphs κ) (h : κ.IsInaccessible) : HasHulls κ :=
  ⟨h,buildFromGraphs h m⟩

theorem enough (h : IsStronglyRamsey κ) (D : Set (Operation κ)) (size : #D ≤ κ) :
    ∃ M : Hull κ, ∀ d ∈ D, M.Supports d :=
  buildFromGraphs (inaccessible h) (strongGraphs h) D size

end Ramsey

theorem IsStronglyRamsey.hasHulls {κ : Cardinal.{0}} (h : IsStronglyRamsey κ) :
    HasHulls κ := ⟨Ramsey.inaccessible h,Ramsey.enough h⟩

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
end

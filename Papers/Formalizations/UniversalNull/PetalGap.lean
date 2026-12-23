import Formalizations.UniversalNull.SamplerSplit

/-! Choose a copy of the selected witness avoiding every site and
every private tag of the arbitrary later condition. -/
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

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q : Prep s Ω} {β γ : Ω}

variable {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}
    {L M : Layout.{u}} {A : Address Ω L.active} {C : Set Ω} {α : Ω}

variable {f : Label.{u} → Ω} {t : WitnessTable s L M} {δ : Ω}

variable (a : Cohort Y v A C M f t δ)
    (z : Exhibit Y v A C M β) {i : M.slots} (h : M.active.First i)

variable {a z h} (w : SamplerStage a z h) (j : q ≤ w.stage)

variable (y : Exhibit Y v A C M γ)

structure Petal (a : Cohort Y v A C M f t δ) (q : Prep s Ω)
    {γ : Ω} (y : Exhibit Y v A C M γ) : Prop where
  same : y.code f = t
  lower : ∀ k ∈ q.used, k < δ → k < γ
  upper : ∀ k ∈ y.w.next.used, k < δ

theorem Cohort.petal (a : Cohort Y v A C M f t δ) (q : Prep s Ω) :
    ∃ γ, ∃ y : Exhibit Y v A C M γ, Petal a q y := by
  obtain ⟨γ,_,l,y,e,u⟩ := a.choose q
  exact ⟨γ,y,e,l,u⟩

variable {y} (b : Petal a q y)

include b in
theorem Petal.left (k : (q.front δ).nodes) : (q.front δ).loc k < γ :=
  b.lower _ (q.used_site k.property.1.1) k.property.1.2

include b in
theorem Petal.right (k : M.slots) : y.addr.loc k < δ :=
  b.upper _ (y.w.next.used_site (y.tail.index k).property.1.1)

include b in
theorem Petal.overlap {k : Ω} (u : k ∈ q.tags.dom) (l : k ∈ y.w.next.tags.dom) :
    k ∈ C := by
  by_contra he
  exact (b.lower _ (Or.inl u) (b.upper _ (Or.inl l))).not_ge (y.private_tag l he)

include b j in
theorem Petal.new_tag {k} (l : k ∈ y.w.next.tags.dom) (u : k ∉ q.tags.dom)
    (r : (q.front δ).nodes) : (q.front δ).loc r < k := by
  have e : k ∉ C := fun h => u ((Prep.tags_up j k (w.shared k h).1).1)
  exact (b.left r).trans_le (y.private_tag l e)

include b in
theorem Petal.before_side : y.addr.Before (w.side j) :=
  Address.before_of_lt _ _ fun r s => (b.right r).trans_le ((w.side j).iso.index s).property.1.2

def Petal.joined := y.addr.stack (w.side j) (b.before_side w j)

theorem Petal.after_front : (q.front δ).address.Before (b.joined w j) := by
  apply Address.before_of_lt
  rintro r (s|s)
  · exact (b.left r).trans_le (y.high s)
  exact (show (q.front δ).loc r < δ from r.property.1.2).trans_le
    ((w.side j).iso.index s).property.1.2

def Petal.target := (q.front δ).address.stack (b.joined w j) (b.after_front w j)

theorem Petal.position : (b.target w j).loc =
    Sum.elim (q.front δ).loc (Sum.elim y.addr.loc (w.side j).loc) := by
  rw [Petal.target,Address.stack_loc,Petal.joined,Address.stack_loc]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.TwinTags
import Formalizations.UniversalNull.ArrivalAgreement

/-! Tag constraints on the actual insertion. All old tags below a
new mark occur below the sampler. Fresh petal tags need no test on
the earlier prefix, and all of them lie below the retained sampler
and everything later. -/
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

variable {J : Type u} {F : Routes J} (E : Diagram s (F.stack G) Q)
    {i : I} (h : G.First i)

variable (g : E.Good)

variable {L O : Type u} {M : Routes L} {H : Routes O}
    {V : Diagram s (M.stack ((G.wrap (ULift.{u} Empty)).stack H)) Q'}
    (f : RouteMap F M)
    (m : DiagramMap (E.birth h g)
      (V.along (f.stack (RouteMap.inl (G.wrap (ULift.{u} Empty)) H))))

variable {Ω : Type u} [LinearOrder Ω] {a : L → Ω} {x : I → Ω} {d : Option I ⊕ O → Ω}
    {b : TagBook Ω Q'} {c : TagBook Ω Q}

theorem Diagram.insertion_tags (k : V.Good) (u : #I ≤ 𝔠) (v : #(L ⊕ (Option I ⊕ O)) ≤ 𝔠)
    (room : Room Ω) (old : b.Sound V (Sum.elim a d))
    (new : ∀ t ∈ c.dom, ∀ j p, t < x j → c.val t ∈ E.Low (.inr j) p)
    (first : ∀ j, x j < d (.inl none))
    (fresh : ∀ t ∈ c.dom, t ∉ b.dom → ∀ j, a j < t)
    (agree : ∀ t ∈ b.dom, t ∈ c.dom → ∃ z : (E.later.cut i).X,
      c.val t = (E.later.firstBase h).start.map z ∧
      b.val t = m.out.map ((E.commonBirth h g).map z)) :
    ∃ r : TagBook Ω (V.later.atTop.expanded V.later.focus.frame),
      r.Full ∧ r.Sound V.completeInsert (Sum.elim a (Sum.elim x d)) ∧
      b.Maps r (V.wholeOld k).out ∧ c.Maps r (E.arrival h g f m k) := by
  have l : #L ≤ 𝔠 := (mk_le_of_injective (show Function.Injective (Sum.inl : L → L ⊕ (Option I ⊕ O)) from fun _ _ e => Sum.inl.inj e)).trans v
  have w : #(Option I ⊕ O) ≤ 𝔠 :=
    (mk_le_of_injective (show Function.Injective (Sum.inr : (Option I ⊕ O) → L ⊕ (Option I ⊕ O)) from fun _ _ e => Sum.inr.inj e)).trans v
  apply TagBook.pair (V.complete_good k) (small_sum l (small_sum u w)) room
  · rintro t z (j|j|j) p y
    · exact (V.place_old k).low (.inl j) p (old t z (.inl j) p y)
    · exact V.insert_before k j p (old t z (.inr (.inl none)) True.intro (y.trans (first j)))
    exact (V.place_old k).low (.inr j) p (old t z (.inr j) p y)
  · rintro t z n (j|j|j) p y
    · exact False.elim ((fresh t z n j).not_gt y)
    · exact (E.arrives h g f m k).low (.inr j) p (new t z j p y)
    exact V.insert_after k j p ((E.recovered h g f m).out.map (c.val t))
  intro t l r
  obtain ⟨z,q,p⟩ := agree t l r
  rw [p,q]
  exact congrArg (fun j => j.map z) (E.arrival_agreement h g f m k).symm


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

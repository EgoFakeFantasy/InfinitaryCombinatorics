import Formalizations.UniversalNull.TagPair
import Formalizations.UniversalNull.PetalRanges

/-! The chain-condition amalgam with all tags. Roles in the
common root are kept. Noncommon tags of the second petal come
after every position of the first one. -/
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

variable {Ω : Type u} [LinearOrder Ω] {a : J → Ω} {x y : I → Ω}
    {l r : TagBook Ω Q}

theorem Diagram.twin_tags (k : Room Ω) (u : #I ≤ 𝔠) (v : #J ≤ 𝔠)
    (p : l.Sound E (Sum.elim a x)) (q : r.Sound E (Sum.elim a y))
    (common : ∀ t ∈ l.dom, t ∈ r.dom → t < x i ∧ l.val t = r.val t)
    (fresh : ∀ t ∈ r.dom, t ∉ l.dom → ∀ j, x j < t) :
    ∃ d : TagBook Ω ((E.later.sharp h).start.joined (E.later.sharp h).start),
      d.Full ∧ d.Sound (E.twins h) (Sum.elim a (Sum.elim x y)) ∧
      l.Maps d (E.later.twinLeft h (g.pull Sum.inr)).out ∧
      r.Maps d (E.later.twinRight h (g.pull Sum.inr)).out := by
  apply TagBook.pair (E.twins_good h g) (small_sum v (small_sum u u)) k
  · rintro t z (j|j|j) m b
    · exact (E.place_left h g).low (.inl j) m (p t z (.inl j) m b)
    · exact (E.place_left h g).low (.inr j) m (p t z (.inr j) m b)
    exact E.twins_below h g j m _
  · rintro t z n (j|j|j) m b
    · exact (E.place_right h g).low (.inl j) m (q t z (.inl j) m b)
    · exact False.elim ((fresh t z n j).not_gt b)
    exact (E.place_right h g).low (.inr j) m (q t z (.inr j) m b)
  intro t l' r'
  obtain ⟨b,e⟩ := common t l' r'
  rw [← e]
  exact E.twins_common h g (p t l' (.inr i) h.main b)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

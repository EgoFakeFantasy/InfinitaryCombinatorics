import Formalizations.UniversalNull.BirthTags

/-! Recover the initial condition under the installed sampler.
Surjectivity of its own tagging map puts its whole top below the
first mark of the petal. -/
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

variable {K : Type u} {H : Routes K} {U : Diagram s H R}
    {f : RouteMap H F} {b : TagBook Ω R}

theorem Diagram.keep_original (m : DiagramMap U (E.earlier.along f))
    (u : b.Full) (p : l.Sound E (Sum.elim a x)) (v : b.Maps l m.out)
    (q : ∀ t ∈ b.dom, t < x i)
    {d : TagBook Ω (E.later.bud h (g.pull Sum.inr)).Y}
    (w : ∀ t ∈ b.dom, t ∈ d.dom ∧ ∃ z,
      l.val t = (E.later.firstBase h).start.map z ∧ d.val t = (E.commonBirth h g).map z) :
    ∃ k : DiagramMap U ((E.birth h g).earlier.along f), b.Maps d k.out := by
  have r : m.out.Through (E.later.firstBase h).start :=
    TagBook.Maps.through p u v (.inr i) h.main q
  let j := m.out.factor (E.later.firstBase h).start r
  have e := m.out.factor_eq (E.later.firstBase h).start r
  refine ⟨E.birthArrow h g f m j e,?_⟩
  intro t y
  obtain ⟨z,k,he,hk⟩ := w t y
  have s : k = j.map (b.val t) := (E.later.firstBase h).start.inj
    ((he.symm.trans (v t y).2).trans (congrArg (fun a => a.map (b.val t)) e).symm)
  exact ⟨z,hk.trans (congrArg (E.commonBirth h g).map s)⟩

theorem Diagram.add_list_tags {b : TagBook Ω Q} {a : I → Ω}
    (D : Diagram s G Q) (g : D.Good) (k : #I ≤ 𝔠) (room : Room Ω)
    (p : b.Sound D a) {L : Type u} (c : L → BoundedHull Q) (δ : Ω) :
    ∃ d : TagBook Ω (CutMark.listing s c).Y, d.Full ∧
      d.Sound (D.appendList c) (Sum.elim a (fun _ => δ)) ∧ b.Maps d (D.appendMap c g).out := by
  have v : (b.up (D.appendMap c g).out).Sound (D.appendList c)
      (Sum.elim a (fun _ => δ)) := by
    rintro t l (j|j) h e
    · exact TagBook.Sound.up a p (D.appendMap c g) t l j h e
    exact Diagram.stack_low D ((CutMark.listing s c).beforeBase
      (CutMark.listing s c).emptyBase rfl) j h (b.val t)
  have y : #(ULift.{u} Empty) ≤ 𝔠 := (mk_le_aleph0_iff.mpr inferInstance).trans aleph0_le_continuum
  obtain ⟨d,f,t,m⟩ := v.fill room (small_sum k (small_option y)) (D.append_good c g).size
  exact ⟨d,f,t,(TagBook.Maps.up b _).trans m⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

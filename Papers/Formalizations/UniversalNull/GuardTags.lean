import Formalizations.UniversalNull.GuardAvoids
import Formalizations.UniversalNull.TagValues

/-! Use disjoint sequences of positions for the potential random
points. Every preparation leaves some sequence entirely free. The input of a
simultaneous extension can be placed there, even below existing marks. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Ω : Type u} [LinearOrder Ω]
variable {p q : Prep s Ω} {v : p.Q} {B : Completion (Joint s Ω)}
variable {Q R : Type u} [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra R]

theorem vacant_word (e : (I × ℕ) ↪ Ω) (large : 𝔠 < #I) (p : Prep s Ω) :
    ∃ i, ∀ n, e (i,n) ∉ p.tags.dom := by
  by_contra! h
  choose f k using h
  let t (i : I) : p.tags.dom := ⟨e (i,f i),k i⟩
  have g : Function.Injective t := fun _ _ a =>
    (Prod.mk.inj (e.injective (congrArg Subtype.val a))).1
  exact large.not_ge ((mk_le_of_injective g).trans p.tags.small)

theorem Prep.random_word (p : Prep s Ω) (room : Room Ω) (μ : Measure Bits)
    [IsProbabilityMeasure μ] (f : ℕ ↪ Ω) (free : ∀ n, f n ∉ p.tags.dom)
    (L : BoundedHull p.Q) (k : L.bound = WindowBound.constant p.Q μ) :
    ∃ q, ∃ l : q ≤ p, ∃ a : ℕ → q.Q, (∀ n, q.Read (tagValue s (f n)) (a n)) ∧
      (L.shell.up (Prep.up l).map).belongs a = ⊥ := by
  let m := p.diagram.randomMap μ p.good
  let b := p.tags.up m.out
  let c : TagBook Ω (Extension μ p.Q) :=
    ⟨range f,inputWord μ p.Q ∘ Function.invFun f,
      (mk_le_aleph0_iff.mpr (countable_range _).to_subtype).trans aleph0_le_continuum⟩
  have hc : c.Sound (p.diagram.random μ) p.support.loc := by
    rintro _ ⟨n,rfl⟩ i a _
    exact inputWord_low μ p.diagram i a _
  have hc' : c.Maps (b.merge c) (Endpoint.ident _) := by
    apply TagBook.merge_right
    rintro _ old ⟨n,rfl⟩
    exact (free n old).elim
  have hb : b.Sound (p.diagram.random μ) p.support.loc := TagBook.Sound.up _ p.sound m
  obtain ⟨d,full,sound,step⟩ := (hb.merge hc).fill room p.support.node_size
    (p.good.random μ).size
  let q : Prep s Ω :=
    ⟨p.support,Extension μ p.Q,p.diagram.random μ,p.good.random μ,d,full,sound⟩
  have old : p.tags.Maps q.tags m.out := by
    intro i h
    obtain ⟨x,y⟩ := (b.merge_left c) i h
    obtain ⟨a,z⟩ := step i x
    exact ⟨a,z.trans y⟩
  have l : q ≤ p := ⟨Subset.rfl,m,old⟩
  have eq : Prep.up l = m.out := TagBook.Maps.unique p.full (Prep.tags_up l) old
  refine ⟨q,l,inputWord μ p.Q,fun n => ?_,?_⟩
  · obtain ⟨a,z⟩ := hc' (f n) (mem_range_self n)
    obtain ⟨x,y⟩ := step (f n) a
    have g : q.tags.val (f n) = inputWord μ p.Q n :=
      (y.trans z).trans (congrArg (inputWord μ p.Q) (Function.leftInverse_invFun f.injective n))
    exact g ▸ (Prep.read_tag (p := q) x)
  rw [eq]
  exact L.guard_avoids k

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

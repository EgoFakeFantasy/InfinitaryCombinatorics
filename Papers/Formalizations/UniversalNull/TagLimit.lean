import Formalizations.UniversalNull.TagSupply
import Formalizations.UniversalNull.GrowingGood

/-! Capture at the limit of a growing chain. Any one old tag and
any one old mark occur together by a common later stage. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I κ : Type u} [LinearOrder κ] {s : CutLaw} {G : Routes I}

variable {A : Schedule κ I} {T : κ → Type u} [∀ t, CompleteBooleanAlgebra (T t)]
    {D : ∀ r, Diagram s (G.pull (A.atStage r)) (T r)}
    (E : Growing D)
variable [WellFoundedLT κ] (p : E.Regular)

variable {Ω : Type u} [LinearOrder Ω] (b : ∀ t, TagBook Ω (T t))

def Growing.Tags :=
  ∀ {r t} (h : r ≤ t), (b r).Maps (b t) (E.step h).out

variable {b} (a : I → Ω)

theorem Growing.Tags.agree (k : E.Tags b) (j : Ω) (r t : κ)
    (u : j ∈ (b r).dom) (v : j ∈ (b t).dom) :
    (E.out r).map ((b r).val j) = (E.out t).map ((b t).val j) := by
  obtain ⟨z,x,y⟩ := exists_ge_ge r t
  have s (w) (l : w ≤ z) (m : j ∈ (b w).dom) :
      (E.out z).map ((b z).val j) = (E.out w).map ((b w).val j) := by
    rw [(k l j m).2]
    exact E.tops.into_old l _
  exact (s r x u).symm.trans (s t y v)

theorem Growing.Tags.limit (k : E.Tags b) (n : #κ ≤ 𝔠) :
    ∃ d : TagBook Ω E.tops.limit, d.dom = ⋃ i, (b i).dom ∧
      ∀ i, (b i).Maps d (E.out i) := by
  classical
  let S := ⋃ i, (b i).dom
  have s (t : Ω) (m : t ∈ S) : ∃ i, t ∈ (b i).dom := mem_iUnion.mp m
  let d : TagBook Ω E.tops.limit := ⟨S,fun t =>
    if h : t ∈ S then (E.out (s t h).choose).map ((b (s t h).choose).val t) else ⊥,
    small_iUnion n (fun i => (b i).small)⟩
  refine ⟨d,rfl,?_⟩
  intro i t h
  have m : t ∈ S := mem_iUnion.mpr ⟨i,h⟩
  exact ⟨m,(dif_pos m).trans (Growing.Tags.agree E k t _ i (s t m).choose_spec h)⟩

theorem Growing.tag_supply (k : E.Tags b) (n : #κ ≤ 𝔠)
    (q : ∀ r, (b r).Sound (D r) (a ∘ A.atStage r))
    (r : Room Ω) (size : #I ≤ 𝔠) (o : κ) (p : E.Regular) :
    ∃ d : TagBook Ω E.tops.limit, d.Full ∧ d.Sound E.limit a ∧
      ∀ t, (b t).Maps d (E.into p t).out := by
  obtain ⟨d,sd,old⟩ := Growing.Tags.limit E k n
  have u : d.Sound E.limit a := by
    intro t h i l y
    rw [sd] at h
    obtain ⟨w,m⟩ := mem_iUnion.mp h
    obtain ⟨j,c⟩ := A.covers i
    obtain ⟨z,x,bz⟩ := exists_ge_ge w j
    have f := (k x t m).1
    rw [(old z t f).2]
    exact (TagBook.Sound.up (a ∘ A.atStage z) (q z) (E.into p z)) t f ⟨i,A.mono bz c⟩ l y
  obtain ⟨v,x,y,z⟩ := u.fill r size (E.good_limit p o n).size
  exact ⟨v,x,y,fun t => (old t).trans z⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

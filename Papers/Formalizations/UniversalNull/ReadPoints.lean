import Formalizations.UniversalNull.ReadOperations
import Formalizations.UniversalNull.CompactTruth

/-! Arbitrary real names, countable trees, and their actual Boolean
membership values can be read in one small top. -/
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
variable {J : Type u} {F : Routes J}

variable {S T U : MarkSupport Ω}

variable {p q r : Prep s Ω}

variable {B C : Completion (Joint s Ω)}

variable {x y : ℕ → Completion (Joint s Ω)} {a b : ℕ → p.Q}

theorem Prep.read_countable (room : Room Ω) {α : Type} [Countable α]
    (v : α → Completion (Joint s Ω)) (p : Prep s Ω) :
    ∃ q ≤ p, ∃ a : α → q.Q, ∀ i, q.Read (v i) (a i) := by
  obtain ⟨q,h,f,d⟩ := Prep.read_many room
    ((mk_le_aleph0_iff.mpr (inferInstance : Countable (ULift.{u} α))).trans aleph0_le_continuum)
    (fun i => v i.down) p
  exact ⟨q,h,fun i => f ⟨i⟩,fun i => d ⟨i⟩⟩

def sameBits {A : Type*} [CompleteBooleanAlgebra A] (x y : ℕ → A) :=
  ⨅ n, (x n ⊓ y n) ⊔ ((x n)ᶜ ⊓ (y n)ᶜ)

theorem Prep.read_same (f : ∀ i, p.Read (x i) (a i)) (g : ∀ i, p.Read (y i) (b i)) :
    p.Read (sameBits x y) (sameBits a b) :=
  Prep.read_iInf fun i => ((f i).inf (g i)).sup ((f i).compl.inf (g i).compl)

theorem Prep.read_tree (room : Room Ω) (K : CompactTree (Completion (Joint s Ω)))
    (p : Prep s Ω) :
    ∃ q ≤ p, ∃ L : CompactTree q.Q, ∀ n z, q.Read (K n z) (L n z) := by
  obtain ⟨q,h,f,d⟩ := Prep.read_countable room
    (fun i : Σ n : ℕ, Fin n → Bool => K i.1 i.2) p
  exact ⟨q,h,fun n z => f ⟨n,z⟩,fun n z => d ⟨n,z⟩⟩

theorem Prep.read_inTree {K : CompactTree (Completion (Joint s Ω))} {L : CompactTree p.Q}
    (d : ∀ n z, p.Read (K n z) (L n z)) (f : ∀ i, p.Read (x i) (a i)) :
    p.Read (inTree K x) (inTree L a) := by
  have e (t : Bool) (i) : p.Read (disagreeBit t (x i)) (disagreeBit t (a i)) := by
    cases t
    · exact f i
    exact (f i).compl
  exact Prep.read_iInf fun n => Prep.read_iInf fun z =>
    (d n z).sup (Prep.read_iSup fun i => e (z i) i)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

import Formalizations.UniversalNull.PreparationOrder

/-! A charge excludes a continuum of disjoint nonempty intervals
in an increasing chain. -/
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

theorem Charged.no_intervals (c : Charged Q) [LinearOrder I] (n : #I = 𝔠)
    (a b : I → Q) (grow : ∀ i, a i < b i) (ord : ∀ i j, i < j → b i ≤ a j) :
    False := by
  let d (i : I) := b i ⊓ (a i)ᶜ
  have pos (i) : d i ≠ ⊥ := fun e =>
    (grow i).not_ge (disjoint_compl_right_iff.mp (disjoint_iff.mpr e))
  have left (i j) (l : i < j) : Disjoint (d i) (d j) :=
    (disjoint_compl_right_iff.mpr (ord i j l)).mono inf_le_left inf_le_right
  have sep (i j) (h : i ≠ j) : d i ⊓ d j = ⊥ := by
    rcases h.lt_or_gt with l|l
    · exact disjoint_iff.mp (left i j l)
    exact disjoint_iff.mp (left j i l).symm
  have inj : Function.Injective d := by
    intro i j e
    by_contra h
    exact pos j (by simpa only [e,inf_idem] using sep i j h)
  have k := c.ccc (range d) (by rintro _ ⟨i,rfl⟩; exact pos i)
    (by rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne; exact sep i j (ne ∘ congrArg d))
  rw [mk_range_eq d inj,n] at k
  exact k.not_ge aleph_one_le_continuum

theorem Prep.up_apply (h : q ≤ p) (k : r ≤ q) (a : p.Q) :
    (Prep.up k).map ((Prep.up h).map a) = (Prep.up (k.trans h)).map a :=
  congrArg (fun t => t.map a) (Prep.up_trans h k)

theorem Endpoint.strict_map (j : Endpoint Q R) : StrictMono j.map :=
  (OrderHomClass.mono j.map).strictMono_of_injective j.inj


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

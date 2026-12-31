import Formalizations.UniversalNull.PlainSubsets
import Formalizations.UniversalNull.ScaleBudgets
import Formalizations.UniversalNull.ScaleTranslation

/-! The rows of an internal cover are tested only on genuine clopens.
In the two-valued setting every external row can also be lifted. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable {U : StandardWorld.{u}}

variable (r : Ruler U)

def StandardWorld.traceRow (S : U.model.Domain) : Set Window :=
  {W | U.model.mem (U.win W) S}

theorem StandardWorld.row_joins (S : U.model.Domain) :
    JoinClosed_d U.model U.C S ↔
      ∀ W ∈ U.traceRow S, ∀ V ∈ U.traceRow S, W ⊔ V ∈ U.traceRow S := by
  unfold JoinClosed_d
  simp only [StandardWorld.forall_clopen,U.join_iff]
  refine ⟨fun h W a V b => h W V _ rfl a b,?_⟩
  rintro h W V T rfl a b
  exact h W a V b

theorem StandardWorld.row_covers (X S : U.model.Domain) :
    RowCovers_d U.model U.P U.C X S ↔
      ∀ x ∈ U.traceBits X, ∃ W ∈ U.traceRow S, x ∈ W := by
  constructor
  · intro h x k
    obtain ⟨i,hi,l,rfl⟩ := k
    obtain ⟨W,w,a,b⟩ := h _ hi l
    obtain ⟨V,rfl⟩ := U.ordinary_window w
    exact ⟨V,a,((U.win_spec V i).mp b).2⟩
  intro h p hp k
  obtain ⟨W,a,b⟩ := h (U.read p) ⟨p,hp,k,rfl⟩
  exact ⟨_,U.win_mem W,a,(U.win_spec W p).mpr ⟨hp,b⟩⟩

theorem Ruler.layer_test (t X S : U.model.Domain) (j : ℕ) :
    Layer_d U.model U.P U.C
      U.E r.D r.d t X (U.nat j) S ↔
    ⊥ ∈ U.traceRow S ∧
      (∀ W ∈ U.traceRow S, ∀ V ∈ U.traceRow S, W ⊔ V ∈ U.traceRow S) ∧
      (∀ W ∈ U.traceRow S, r.cuts t W (precision j)) ∧
      ∀ x ∈ U.traceBits X, ∃ W ∈ U.traceRow S, x ∈ W := by
  unfold Layer_d RowSmall_d
  rw [← U.empty_window,U.row_joins,U.row_covers,StandardWorld.forall_clopen]
  simp only [r.budget_iff]
  rfl

section
variable {V : Viewer Prop}

theorem Viewer.write_row (R : Set Window) : ∃ S, V.toWorld.traceRow S = R := by
  obtain ⟨S,h⟩ := V.small_range (fun i : R => V.toWorld.win i.val)
  refine ⟨S,Set.ext fun W => (h (V.toWorld.win W)).trans ⟨?_,fun w => ⟨⟨W,w⟩,rfl⟩⟩⟩
  rintro ⟨i,e⟩
  exact (V.toWorld.win_inj e).symm ▸ i.property

theorem Viewer.real_read (x : Bits) : V.toWorld.read (V.realPoint x) = x := by
  have a (n : ℕ) : YesMetaZFC.SetTheory.Internal.Num_d (M := V.model) n (V.proj (checkNat n)) := by
    induction n with
    | zero => exact V.empty_check
    | succ n ih => exact ⟨_,ih,V.check_succ _⟩
  funext n
  have e : V.toWorld.nat n = V.proj (checkNat n) :=
    YesMetaZFC.SetTheory.Internal.num_unique_l V.extensional (V.toWorld.number n) (a n)
  rw [Bool.eq_iff_iff]
  refine (V.toWorld.digit (V.realPoint x) n).trans ?_
  rw [e]
  change V.model.mem _ (V.proj (bitSet (plainBits Prop x))) ↔ _
  rw [V.bit_mem,plainBits_point]

theorem Viewer.world_trace (X : V.model.Domain) :
    V.toWorld.traceBits X = V.traceBits X := by
  refine Set.ext fun x => ?_
  have e := V.toWorld.trace_mem (i := V.realPoint x) (V.real_mem x) X
  rw [V.real_read] at e
  exact e

theorem Ruler.outer_test (r : Ruler V.toWorld) (t X : V.model.Domain) :
    Outer_d V.toWorld.model V.toWorld.w V.toWorld.P V.toWorld.C V.toWorld.E r.D r.d t X ↔
      V.model.MemberSubset X (V.proj (powerName Prop)) ∧ CutOuter (r.cuts t) (V.traceBits X) := by
  rw [← V.world_trace]
  unfold Outer_d CutOuter
  rw [StandardWorld.forall_nat (U := V.toWorld)]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨S,h⟩
    exact ⟨_,(r.layer_test t X S j).mp h⟩
  rintro ⟨R,h⟩
  obtain ⟨S,rfl⟩ := Viewer.write_row (V := V) R
  exact ⟨S,(r.layer_test t X S j).mpr h⟩

end


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

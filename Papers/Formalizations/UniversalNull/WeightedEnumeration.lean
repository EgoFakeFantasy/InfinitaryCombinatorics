import Formalizations.UniversalNull.ClosedMatchings
import Formalizations.UniversalNull.ProductSections
import Formalizations.UniversalNull.TagLists
import Formalizations.UniversalNull.PairTable

/-! # Transport a table through an injection named by the forcing -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

/-! The product generic supplies two injections. Boolean
orthogonality is required both along a row and down a column. -/
section
open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I J L : Type} {m : Cardinal.{0}}

variable {B D : Type} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra D]

structure Numbering (B I J : Type) [CompleteBooleanAlgebra B] where
  atIndex : I → J → B
  total : ∀ i, (⨆ j, atIndex i j) = ⊤
  row : ∀ i j k, j ≠ k → atIndex i j ⊓ atIndex i k = ⊥
  col : ∀ j i k, i ≠ k → atIndex i j ⊓ atIndex k j = ⊥

def Numbering.map (e : Numbering B I J) (f : CompleteLatticeHom B D) :
    Numbering D I J where
  atIndex i j := f (e.atIndex i j)
  total i := by rw [← _root_.map_iSup,e.total,TopHomClass.map_top]
  row i j k n := by rw [← InfHomClass.map_inf,e.row _ _ _ n,BotHomClass.map_bot]
  col j i k n := by rw [← InfHomClass.map_inf,e.col _ _ _ n,BotHomClass.map_bot]

def matchValue (m : Cardinal.{0}) (i : I) (j : J) : Completion (PartialMatching m I J) :=
  ⨆ p : {p : PartialMatching m I J // (i,j) ∈ p.graph}, cone p.val

theorem matchValue.total (h : ℵ₀ ≤ m) (d : m < #J) (i : I) :
    (⨆ j : J, matchValue m i j) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  apply cone_le_iSup_iff.mpr
  intro q _
  obtain ⟨v,k,j,b⟩ := q.domain h d i
  exact ⟨v,k,j,le_iSup_of_le ⟨v,b⟩ le_rfl⟩

theorem matchValue.unique {i k : I} {j l : J}
    (e : matchValue m i j ⊓ matchValue m k l ≠ ⊥) : i = k ↔ j = l := by
  by_contra no
  apply e
  unfold matchValue
  rw [iSup_inf_eq]
  apply bot_unique
  refine iSup_le fun p => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun q => ?_
  by_contra n
  obtain ⟨v,a,b⟩ := cone_compat.mp (show cone p.val ⊓ cone q.val ≠ ⊥ from
    fun t => n t.le)
  change p.val.graph ⊆ v.graph at a
  change q.val.graph ⊆ v.graph at b
  exact no (v.pairs _ (a p.property) _ (b q.property))

def matchNumbering (I : Type) (h : ℵ₀ ≤ m) (d : m < #J) :
    Numbering (Completion (PartialMatching m I J)) I J where
  atIndex := matchValue m
  total := matchValue.total h d
  row i j k n := by
    by_contra bad
    exact n ((matchValue.unique bad).mp rfl)
  col j i k n := by
    by_contra bad
    exact n ((matchValue.unique bad).mpr rfl)

end

/-! Transport a ground enumeration across the injection name.
The output is single-valued, and each pair is listed in at least one
direction. A row may omit an index outside the range of the injection. -/
section
open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I J L : Type} {m : Cardinal.{0}}

variable {B : Type} [CompleteBooleanAlgebra B]

structure WeightedRows (B I L : Type) [CompleteBooleanAlgebra B] where
  val : I → L → I → B
  single : ∀ i n j k, j ≠ k → val i n j ⊓ val i n k = ⊥
  pair : ∀ i j, (⨆ n, val i n j ⊔ val j n i) = ⊤

def Numbering.rows (e : Numbering B I J) {g : J → L → J} (k : PairLists g) :
    WeightedRows B I L where
  val i n j := ⨆ a, e.atIndex i a ⊓ e.atIndex j (g a n)
  single := by
    intro i n j t d
    rw [iSup_inf_eq]
    apply bot_unique
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b => ?_
    by_cases h : a = b
    · subst b
      exact (inf_le_inf inf_le_right inf_le_right).trans (e.col _ _ _ d).le
    exact (inf_le_inf inf_le_left inf_le_left).trans (e.row _ _ _ h).le
  pair := by
    intro i j
    apply top_unique
    apply le_trans (show ⊤ ≤ (⨆ a, e.atIndex i a) ⊓ (⨆ b, e.atIndex j b) by
      rw [e.total,e.total,inf_top_eq])
    rw [iSup_inf_eq]
    refine iSup_le fun a => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun b => ?_
    obtain ⟨n,h|h⟩ := k a b
    · subst b
      exact le_iSup_of_le n (le_sup_of_le_left (le_iSup_of_le a le_rfl))
    subst a
    exact le_iSup_of_le n (le_sup_of_le_right (le_iSup_of_le b (inf_comm _ _).le))

end

/-! Turn the weighted graph into a name for the original
ternary relation. The index can be a natural number or a set label. -/
section
open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

open YesMetaZFC.Model.Forcing

variable {I L : Type} {B : Type} [CompleteBooleanAlgebra B]
    (e : WeightedRows B I L) {π : L → Name B}

def WeightedRows.table (π : L → Name B) : Name B :=
  gridName (fun p : I × L => namePair (letter B p.1) (π p.2))
    (letter B) (fun p j => e.val p.1 p.2 j)

theorem WeightedRows.entry (d : SeparatedNames π) (U : Viewer B) (i : I) (l : L) (j : I) :
    TernaryRel_d U.model (U.proj (e.table π)) (U.proj (letter B i))
      (U.proj (π l)) (U.proj (letter B j)) ↔ U.holds (e.val i l j) := by
  rw [ternary_proj]
  exact (grid_read ((SeparatedNames.letter B I).pair d) (SeparatedNames.letter B I)
    (fun p j => e.val p.1 p.2 j) (i,l) j U).symm

theorem WeightedRows.covers (d : SeparatedNames π) (i j : I) :
    ∀ U : Viewer B, ∃ n, U.model.mem n (U.proj (packet π)) ∧
      (TernaryRel_d U.model (U.proj (e.table π)) (U.proj (letter B i)) n (U.proj (letter B j)) ∨
       TernaryRel_d U.model (U.proj (e.table π)) (U.proj (letter B j)) n (U.proj (letter B i))) := by
  let P (U : Viewer B) := ∃ n, U.model.mem n (U.proj (packet π)) ∧
      (TernaryRel_d U.model (U.proj (e.table π)) (U.proj (letter B i)) n (U.proj (letter B j)) ∨
       TernaryRel_d U.model (U.proj (e.table π)) (U.proj (letter B j)) n (U.proj (letter B i)))
  have w : Visible P := by unfold P; visible_names
  have b : (⊤ : B) ≤ valOf P := by
    rw [← e.pair i j]
    refine iSup_le fun n => Boolean.le_of_points fun V h => (w.read V).mpr ?_
    exact ⟨_,packet_in V π n,by rw [e.entry d,e.entry d]; exact (V.sup _ _).mp h⟩
  exact fun U => w.under.mpr b U U.top

theorem WeightedRows.internal (d : SeparatedNames π) (U : Viewer B) :
    LabelRows_d U.model (U.proj (packet π)) (U.proj (labelsName B I))
      (U.proj (e.table π)) := by
  constructor
  · revert U
    refine every_label (B := B) I ?_ ?_
    · intro; visible_names
    intro i
    refine every_label (B := B) I ?_ ?_
    · intro; visible_names
    exact e.covers d i
  revert U
  refine every_label (B := B) I ?_ ?_
  · intro; visible_names
  intro i
  refine every_label (B := B) I ?_ ?_
  · intro; visible_names
  intro j
  refine every_label (B := B) I ?_ ?_
  · intro; visible_names
  intro k
  refine every_packet π ?_ ?_
  · intro; visible_names
  intro l V
  rw [e.entry d,e.entry d]
  intro x y
  by_cases h : j = k
  · exact congrArg (fun a => V.proj (letter B a)) h
  have z := (V.inf _ _).mpr ⟨x,y⟩
  rw [e.single _ _ _ _ h] at z
  exact (V.bot z).elim

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

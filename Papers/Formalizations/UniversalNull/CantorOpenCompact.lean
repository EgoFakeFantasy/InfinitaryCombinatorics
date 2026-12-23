import Formalizations.UniversalNull.CantorOpenRows

/-! Absolute coverage of a clopen by an internally coded open.
CantorMass.compact_piece produces a finite subcover inside the model.
It stays finite externally, where finite clopen containment is exact. -/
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

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

variable (U : StandardWorld.{u})

theorem StandardWorld.finite_row {J} (h : Finite_d U.pairing U.w J) :
    IsClopen (U.openRow J) := by
  let f (i : U.traceRow J) : U.elements J := ⟨U.win i.val,i.property⟩
  letI := U.finite_elements h
  letI : Finite (U.traceRow J) :=
    Finite.of_injective f (fun _ _ e => Subtype.ext (U.win_inj (congrArg Subtype.val e)))
  exact isClopen_iUnion_of_finite fun i => i.val.isClopen

theorem StandardWorld.compact_cover {S} {W : Window}
    (k : ∀ x, U.model.mem x (U.win W) → U.read x ∈ U.openRow S) :
    (W : Set Bits) ⊆ U.openRow S := by
  obtain ⟨I,_,e,_⟩ := collect_window_rows U.zfc U.P U.C S
  have cl := U.window_clopen (U.win_mem W)
  obtain ⟨J,fin,ji,h⟩ := CantorMass.compact_piece U.zfc U.windows.1 U.windows.2.1 cl
    (I := I) (fun X m => CantorMass.open_of_clopen (U.window_clopen ((e X).mp m).1)) (by
      intro x a
      obtain ⟨V,m,d⟩ := (U.open_mem S _).mp (k _ a)
      exact ⟨_,(e _).mpr ⟨U.win_mem V,m⟩,(U.win_trace (cl.1 x a) V).mp d⟩)
  let V : Window := ⟨_,U.finite_row fin⟩
  have w : W ≤ V := by
    apply U.win_mono
    intro i a
    obtain ⟨T,t,y⟩ := h i a
    obtain ⟨L,rfl⟩ := U.ordinary_window ((e T).mp (ji T t)).1
    exact (U.win_trace (cl.1 i a) V).mp ((U.open_mem J _).mpr
      ⟨L,t,(U.win_trace (cl.1 i a) L).mpr y⟩)
  intro x a
  obtain ⟨L,l,y⟩ := (U.open_mem J x).mp (w a)
  exact (U.open_mem S _).mpr ⟨L,((e _).mp (ji _ l)).2,y⟩

theorem StandardWorld.rows_mono {R S}
    (h : ∀ i, U.model.mem i U.P → U.read i ∈ U.openRow R → U.read i ∈ U.openRow S) :
    U.openRow R ⊆ U.openRow S := by
  intro x a
  obtain ⟨W,m,p⟩ := (U.open_mem _ _).mp a
  refine U.compact_cover (W := W) ?_ p
  intro i t
  obtain ⟨k,g⟩ := (U.win_spec W i).mp t
  exact h _ k ((U.open_mem _ _).mpr ⟨W,m,g⟩)

theorem StandardWorld.code_row (R : U.model.Domain) : U.codedOpen (U.openRow R) := by
  obtain ⟨X,g,k⟩ := U.read_open R
  obtain ⟨S,m,h,_⟩ := U.write_open g
  exact ⟨S,m,Subset.antisymm (U.rows_mono fun i a => ((h i a).trans (k i a).symm).mp)
    (U.rows_mono fun i a => ((k i a).trans (h i a).symm).mp)⟩

theorem StandardWorld.codedOpen_iff (O) :
    U.codedOpen O ↔ ∃ R, U.openRow R = O := by
  refine ⟨fun ⟨S,_,e⟩ => ⟨S,e⟩,?_⟩
  rintro ⟨R,rfl⟩
  exact U.code_row R

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

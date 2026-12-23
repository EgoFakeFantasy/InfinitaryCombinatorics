import Formalizations.UniversalNull.TupleLocalMoves

/-! Finite disjoint-box density by adjoining one input at a time.
Only single-region compression is required, even with many inputs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


variable (F : Stages B A)

theorem local_option (ih : LocalTuple b a hb ha F ι) :
    LocalTuple b a hb ha F (Option ι) := by
  let s := tupleMotion b a hb ha ι
  let t := inputMotion b a hb ha
  let r := tupleMotion b a hb ha (Option ι)
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Input)
  have π : MeasurePreserving e (inputs b a (Option ι)) ((inputs b a ι).prod (law b a)) :=
    MeasurePreserving.symm e.symm
      ⟨e.symm.measurable,Measure.pi_map_piOptionEquivProd (fun _ : Option ι => law b a)⟩
  have comm := rename_action π F.act (s.pair t) r (fun _ _ => rfl)
  have step := compression_diagonal b a hb ha (F.act.append s) ih.1
  have fl := step.transfer (flatten _ _ _) (flatten_action F.act s t)
  refine ⟨fl.transfer (renameInput π A) comm,?_⟩
  intro c hc H contains
  let d := fun i : ι => c (some i)
  let L := cyl (c none)
  have hd : Apart d := fun _ _ ne => hc (by simpa using ne)
  have dis : Disjoint (support d) L := by
    apply disjoint_left.mpr
    intro y hy h
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (hc (show some i ≠ none by simp)) hi h
  let J := H ⊓ localGroup (support d)
  have older (i : ι) : localGroup (cyl (d i)) ≤ J := by
    refine le_inf (contains (some i)) ?_
    exact fun g h => Inside.mono h (subset_iUnion (fun j => cyl (d j)) i)
  have sep : Away J L := by
    intro g h y hy
    exact (show Inside (support d) g from h.2) y (fun a => disjoint_left.mp dis a hy)
  have enlarged := (ih.2 d hd J older).step b a hb ha sep (region_cell (c none)) ih.1
  have old : (F.append (s.pair t)).DenseAt H
      (inputEvent ((inputs b a ι).prod (law b a)) A (rectangle d ×ˢ L)) :=
    (enlarged.shrink (sup_le (show J ≤ H from inf_le_left) (contains none))).transfer
      (flatten _ _ _) (flatten_box A (rectangle_meas d) (cyl_measurable (c none)))
      (flatten_action F.act s t) (flatten_old F s t)
  have eq : e ⁻¹' (rectangle d ×ˢ L) = rectangle c := by
    ext y
    obtain ⟨⟨u,v⟩,rfl⟩ := e.symm.surjective y
    rw [mem_preimage,e.apply_symm_apply]
    exact (cons_rect u v c).symm
  exact old.transfer (renameInput π A)
    (by rw [rename_test π ((rectangle_meas d).prod (cyl_measurable (c none))),eq])
    comm (rename_old F π (s.pair t) r)

theorem finite_local (comp : Compresses (law b a) F.act)
    (dense : ∀ v, v ≠ ⊥ → ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v) :
    LocalTuple b a hb ha F ι := by
  refine Fintype.induction_empty_option (P := fun α => LocalTuple b a hb ha F α)
    ?_ ?_ ?_ ι
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    exact local_reindex b a hb ha F e ih
  · exact local_empty b a hb ha F comp dense
  · intro α _ ih
    exact local_option b a hb ha F ih

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

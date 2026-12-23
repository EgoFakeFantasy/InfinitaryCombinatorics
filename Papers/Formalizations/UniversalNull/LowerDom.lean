import Formalizations.UniversalNull.DominatingValues
import Formalizations.UniversalNull.ListingNames

/-! Apply the library's small-cover theorem even when no enumeration of
the proposed dominating family was fixed in advance. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

open InfinitaryCombinatorics.Forcing.Boolean
variable {B : Type} [CompleteBooleanAlgebra B] {K : Type}

theorem NoDom.internal (h : NoDom B K) (U : Viewer B) :
    BelowDom_d U.pairs (U.proj omegaPacket) (U.proj (labelsName B K)) := by
  have omega : U.proj omegaPacket = U.proj naturals :=
    U.extensional.eq_of_same_members _ _ fun i =>
      ⟨U.omega_packet.2 _ U.omega_name.1 i,U.omega_name.2 _ U.omega_packet.1 i⟩
  rw [omega]
  intro X small valid
  let names (i : ULift.{0} K) := letter B i.down
  obtain ⟨t,cover⟩ := U.small_cover X names small
  let F (i : K) : Digits B :=
    ⟨completeRows (t ⟨i⟩),(complete_partition _).1,(complete_partition _).2⟩
  obtain ⟨d,e⟩ := h.escape F
  have part : PartitionName d.val := ⟨d.total,d.sep⟩
  let z := Boolean.graph d.val
  let p (x : Name B) := (leStar (rows z) (rows x))ᶜ
  have r := Reads.allOf t (p := fun x => functionRegion x ⇨ p x)
    (R := fun V x => V.model.IsSetFunctionFromTo V.pairs x (V.proj naturals)
      (V.proj naturals) → ¬ LeStar_d V.pairs (V.proj naturals) (V.proj z) x)
    (fun x => (function_reads x).imp (leStar_reads z x).neg)
  have all : U.holds (⨅ j, functionRegion (t j) ⇨ p (t j)) := by
    refine U.mono U.top (le_iInf fun j => Boolean.le_of_points fun V _ => ?_)
    rw [V.imp]
    intro hf
    apply ((leStar_reads _ _).neg V).mpr
    rw [V.function_eq _ ((function_reads _ V).mp hf)]
    apply ((leStar_reads _ _).neg V).mp
    have a : leStar d.val (completeRows (t j)) = ⊥ := e j.down
    unfold z
    rw [rows_graph,rows_graph,a,compl_bot]
    exact V.top
  exact ⟨_,U.graph_function part,fun f hf => (r U).mp all f (cover f hf) (valid f hf)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn

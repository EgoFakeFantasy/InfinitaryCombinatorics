import Formalizations.MeetingMADNegative.ExhTransfer
import Formalizations.MeetingMADNegative.SelectiveSupply
import Formalizations.MeetingMADNegative.ProperBudget
import Formalizations.MeetingMADNegative.BudgetSize
import Formalizations.MeetingMADNegative.BudgetLaverProperty
import Formalizations.MeetingMADNegative.GroundLaverBridge
import Formalizations.MeetingMADNegative.TailAllActors
import Formalizations.MeetingMADNegative.BooleanKatetovMap

/-!
# Complete one-factor package for an arbitrary fixed tall summable source

This is the ambient regular-open forcing statement: CH supplies the
selective reservoir, the whole fixed source is partitioned into
literal finite rows, and the actual forcing is proper, real sized,
Laver, and permanently poisons every final AD actor name under the
specified complete-map Laver hypothesis. It is not a claim that the
object-language diamond iteration construction has already been built.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics
open InfinitaryCombinatorics.Forcing
open InfinitaryCombinatorics.SetIdeal
open scoped ENNReal NNReal BigOperators InfinitaryCombinatorics.Forcing
open Filter

structure FixedSourcePackage (E : Set (Set ℕ)) (v : ℕ → ℝ≥0) where
  rows : FixedWeightRows (fun n => (v n : ℝ≥0∞)) Nat.succ (fun _ => 1)
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop
  selective : PairRamsey U
  avoids : ∀ a ∈ E, aᶜ ∈ U
  mad : MAD E
  proper : ProperOnClub (FixedTree U E rows.k rows.m)
  laver : LaverProperty (PacketAlgebra U E (fun t => rows.k t.length) (fun t => rows.m t.length))
  size : Cardinal.mk (FixedTree U E rows.k rows.m) ≤ Cardinal.continuum

abbrev FixedSourcePackage.Order {E v} (P : FixedSourcePackage E v) := FixedTree P.U E P.rows.k P.rows.m
abbrev FixedSourcePackage.B {E v} (P : FixedSourcePackage E v) :=
  PacketAlgebra P.U E (fun t => P.rows.k t.length) (fun t => P.rows.m t.length)

noncomputable def FixedSourcePackage.full {E v} (P : FixedSourcePackage E v) : P.Order :=
  BudgetTree.full P.U E _ _ (fun t => P.rows.k_pos t.length)

/-- CH and the native tall summable input produce an actual one-factor
forcing package with the original source weights. -/
theorem fixed_source_package_CH (CH : Cardinal.continuum.{0} = Cardinal.aleph 1)
    {E : Set (Set ℕ)} (hE : MAD E) (v : ℕ → ℝ≥0) (ht : Tall (summableIdeal v)) :
    Nonempty (FixedSourcePackage E v) := by
  obtain ⟨rows⟩ := fixed_native_summable_rows v Nat.succ (fun _ => 1) ht
  obtain ⟨U,hu,hs,ha⟩ := selective_supply_CH CH hE.1
  refine ⟨⟨rows,U,hu,hs,ha,hE,?_ ,?_ ,BudgetTree.card_le_continuum⟩⟩
  · exact BudgetTree.proper_on_club hu hs (fun t => rows.m_finite t.length)
  · exact BudgetTree.laver_property hu hs (fun t => rows.m_finite t.length)

noncomputable def FixedSourcePackage.sourceWeight {E v} (P : FixedSourcePackage E v) :
    (Σ n, Fin (P.rows.k n)) → ℝ≥0∞ := fun x => v (P.rows.encode x)

theorem FixedSourcePackage.permanent_actor {E v} (P : FixedSourcePackage E v)
    {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom P.B C)
    (hLP : RelativeFiniteLaverAt e Nat.succ)
    (X : ℕ → C) (d : C) (hd : d ≤ e (cone P.full))
    (actor : ∀ a ∈ E, d ≤ equalOld X a ⊔ tailAD X a) :
    d ≤ sourceSummableValue P.sourceWeight
      (preimageBit (fun n Q => e (genericPacket n Q)) X) := by
  rw [← tailRowSummable_eq_source _ (mapped_packet_partition P.free e)]
  exact final_actor_forced_summable P.free P.selective (native_mad_unbounded_hit P.mad)
    P.avoids P.sourceWeight P.rows.m_finite P.rows.weight_le Nat.succ
    P.rows.width_sum e hLP X P.full d hd actor

/-- In particular, ordinary full-extension Laver suffices for this fixed
ground source: the row alphabets and width were already fixed before
the packet stage. -/
theorem FixedSourcePackage.permanent_actor_ground_laver {E v} (P : FixedSourcePackage E v)
    {C : Type} [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom P.B C) (hLP : LaverProperty C)
    (X : ℕ → C) (d : C) (hd : d ≤ e (cone P.full))
    (actor : ∀ a ∈ E, d ≤ equalOld X a ⊔ tailAD X a) :
    d ≤ sourceSummableValue P.sourceWeight
      (preimageBit (fun n Q => e (genericPacket n Q)) X) := by
  have hGrow : Tendsto Nat.succ atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  exact P.permanent_actor e (relativeFiniteLaver_of_laverAt e
    (hLP Nat.succ Nat.succ_pos hGrow)) X d hd actor

noncomputable def FixedSourcePackage.wholeMapName {E v} (P : FixedSourcePackage E v)
    {C : Type} [CompleteBooleanAlgebra C] (e : CompleteLatticeHom P.B C)
    (n x : ℕ) : C :=
  packetMapName (fun n Q => e (genericPacket n Q)) (P.rows.encode.symm n) x

/-- The literal fixed source map is a total function name on the whole
natural number domain, not a map on a selected positive subset. -/
theorem FixedSourcePackage.wholeMap_partition {E v} (P : FixedSourcePackage E v)
    {C : Type} [CompleteBooleanAlgebra C] (e : CompleteLatticeHom P.B C) :
    PartitionName (P.wholeMapName e) := by
  have h := packetMapName_partition (k := P.rows.k) _ (mapped_packet_partition P.free e)
  exact ⟨fun n => h.1 (P.rows.encode.symm n),
    fun n x y hne => h.2 (P.rows.encode.symm n) x y hne⟩

#print axioms fixed_source_package_CH
#print axioms FixedSourcePackage.permanent_actor
#print axioms FixedSourcePackage.permanent_actor_ground_laver
#print axioms FixedSourcePackage.wholeMap_partition
end Formalizations.MeetingMADNegative

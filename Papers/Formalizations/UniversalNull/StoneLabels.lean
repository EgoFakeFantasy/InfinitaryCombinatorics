import Formalizations.UniversalNull.ForestStepForcing
import Formalizations.UniversalNull.ChargeIntegral

/-! Recover precisely the original Boolean algebra as the clopen labels.
Use the same space of points as for charge integration. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState
open scoped Topology

variable {A : Type*} [BooleanAlgebra A]

theorem trace_inf (a b : A) : traceSet (a ⊓ b) = traceSet a ∩ traceSet b := by
  ext x
  simp [traceSet]

theorem trace_sup (a b : A) : traceSet (a ⊔ b) = traceSet a ∪ traceSet b := by
  ext x
  simp [traceSet]

theorem trace_le (a b : A) : traceSet a ⊆ traceSet b ↔ a ≤ b := by
  constructor
  · intro le
    rw [← disjoint_compl_right_iff,disjoint_iff]
    by_contra no
    obtain ⟨x,hx⟩ := point_of_pos no
    rw [InfHomClass.map_inf,map_compl'] at hx
    exact hx.2 (le hx.1)
  intro h x hx
  have e := congrArg traceSet (inf_eq_left.mpr h)
  rw [trace_inf] at e
  exact (show x ∈ traceSet a ∩ traceSet b from e.symm ▸ hx).2

scoped instance traceTopology (A : Type*) [BooleanAlgebra A] : TopologicalSpace (Point A) where
  IsOpen U := ∀ x ∈ U, ∃ a, x ∈ traceSet a ∧ traceSet a ⊆ U
  isOpen_univ x _ := ⟨⊤,by simp [traceSet],subset_univ _⟩
  isOpen_inter _ _ hu hv x hx := by
    obtain ⟨a,ha,la⟩ := hu x hx.1
    obtain ⟨b,hb,lb⟩ := hv x hx.2
    exact ⟨a ⊓ b,by rw [trace_inf]; exact ⟨ha,hb⟩,by rw [trace_inf]; exact inter_subset_inter la lb⟩
  isOpen_sUnion _ h x hx := by
    obtain ⟨s,hs,xs⟩ := hx
    obtain ⟨a,ha,le⟩ := h s hs x xs
    exact ⟨a,ha,le.trans (subset_sUnion_of_mem hs)⟩

theorem trace_open (a : A) : IsOpen (traceSet a) := fun _ hx => ⟨a,hx,Subset.rfl⟩

def stoneLabel (a : A) : Label (Point A) := ⟨traceSet a,by
  have e : (traceSet a)ᶜ = traceSet aᶜ := by ext x; simp [traceSet,map_compl']
  exact ⟨isOpen_compl_iff.mp (e.symm ▸ trace_open aᶜ),trace_open a⟩⟩

scoped instance traceCompact (A : Type*) [BooleanAlgebra A] : CompactSpace (Point A) where
  isCompact_univ := by
    apply isCompact_iff_ultrafilter_le_nhds.mpr
    intro F _
    let x : Point A := {
      toFun := fun a => traceSet a ∈ F
      map_bot' := by simp [traceSet]
      map_top' := by simp [traceSet]; exact (show univ ∈ (F : Filter (Point A)) from univ_mem)
      map_inf' := fun a b => by rw [trace_inf]; exact propext inter_mem_iff
      map_sup' := fun a b => by rw [trace_sup]; exact propext Ultrafilter.union_mem_iff }
    refine ⟨x,mem_univ _,le_nhds_iff.mpr ?_⟩
    intro s hs op
    obtain ⟨a,ha,le⟩ := op x hs
    exact mem_of_superset (show traceSet a ∈ (F : Filter (Point A)) from ha) le

scoped instance traceNonempty (A : Type*) [BooleanAlgebra A] [Nontrivial A] : Nonempty (Point A) :=
  ⟨(point_of_pos (top_ne_bot : (⊤ : A) ≠ ⊥)).choose⟩

theorem label_onto : Function.Surjective (stoneLabel (A := A)) := by
  classical
  intro u
  choose a ha sub using fun x : u.val => u.property.isOpen x.val x.property
  obtain ⟨s,hs⟩ := u.property.isClosed.isCompact.elim_finite_subcover
    (fun x => traceSet (a x)) (fun _ => trace_open _) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha _⟩)
  have eq (t : Finset u.val) : traceSet (t.sup a) = ⋃ i ∈ t, traceSet (a i) := by
    induction t using Finset.induction_on with
    | empty => ext; simp [traceSet]
    | insert i t h ih => rw [Finset.sup_insert,trace_sup,ih,Finset.set_biUnion_insert]
  exact ⟨s.sup a,Subtype.ext ((eq s).trans (Subset.antisymm (iUnion₂_subset fun i _ => sub i) hs))⟩

def stoneIso (A : Type*) [BooleanAlgebra A] : A ≃o Label (Point A) :=
  OrderIso.ofSurjective (f := (⟨⟨stoneLabel,fun a b e => le_antisymm
    ((trace_le a b).mp (congrArg Subtype.val e).le)
    ((trace_le b a).mp (congrArg Subtype.val e).ge)⟩,trace_le _ _⟩ : A ↪o Label (Point A))) label_onto

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest

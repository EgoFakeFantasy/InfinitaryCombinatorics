import InfinitaryCombinatorics.Forcing.Boolean.Slots

/-! The Boolean matrix of a slalom and local repair of its row partitions. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

variable {h : ℕ → ℕ} {v : ∀ n, NatSlot h n → B}

def slotMatrix (v : ∀ n, NatSlot h n → B) (n a : ℕ) :=
  ⨆ j : NatSlot h n, ⨆ _ : a ∈ j.val, v n j

theorem slot_le (hv : PartitionName v) (n : ℕ) (j : NatSlot h n) :
    v n j ≤ slotEvent h (graph (slotMatrix v)) n j := by
  unfold slotEvent fiber
  rw [rows_graph]
  apply Name.of_mem
  · intro t
    change v n j ⊓ (⨆ a, slotMatrix v n a ⊓ Name.eqv t (num a)) ≤ _
    rw [inf_iSup_eq,finiteSet,mem_family]
    refine iSup_le fun a => ?_
    rw [← inf_assoc,slotMatrix,inf_iSup_eq,iSup_inf_eq]
    refine iSup_le fun i => ?_
    by_cases e : j = i
    · subst i
      by_cases ha : a ∈ j.val
      · exact inf_le_right.trans (le_iSup (fun l : j.val => Name.eqv t (num l.val)) ⟨a,ha⟩)
      · simp [ha]
    · rw [inf_iSup_eq,iSup_inf_eq]
      exact iSup_le fun _ => by rw [hv.2 n j i e,bot_inf_eq]; exact bot_le
  · intro t
    rw [finiteSet,mem_family,inf_iSup_eq]
    refine iSup_le fun a => ?_
    change _ ≤ ⨆ b, slotMatrix v n b ⊓ Name.eqv t (num b)
    exact le_iSup_of_le a.val (inf_le_inf_right _ (le_iSup_of_le j (le_iSup_of_le a.property le_rfl)))

theorem slot_disjoint (h : ℕ → ℕ) (s : Name B) (n : ℕ) (i j : NatSlot h n) (ne : i ≠ j) :
    slotEvent h s n i ⊓ slotEvent h s n j = ⊥ := by
  refine bot_unique (le_of_points fun V hv => ?_)
  rw [V.inf] at hv
  exact (ne (Subtype.ext (V.finiteSet_injective
    (((V.eq _ _).mpr hv.1).symm.trans ((V.eq _ _).mpr hv.2))))).elim

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate WidthSlot_d / widthSlot_m (w h s x) in M using I :=
  ⟪∃ k ∈ w, Formula.satisfies_orderedPairMem_iff(x,k,h) ∧ slotAt_sat_l(w,s,x,k)⟫

theorem Point.slot_valid (U : Point B) (hv : PartitionName v) :
    Slalom_d U.pairs (U.proj naturals) (U.proj (width h)) (U.proj (graph (slotMatrix v))) := by
  let s := graph (slotMatrix v)
  let p (x : Name B) := value (((args s x).push (width h)).push naturals)
    (widthSlot_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
  let R := fun (V : Point B) x => ∃ k, V.model.mem k (V.proj naturals) ∧
    V.model.PairMember V.pairs x k (V.proj (width h)) ∧
    SlotAt_d V.pairs (V.proj naturals) (V.proj s) x k
  have read (x : Name B) : Reads (p x) (fun V => R V (V.proj x)) := by
    intro V
    unfold p
    rw [← V.truth,widthSlot_sat_l V.pairs V.extensional]
    rfl
  refine ⟨U.graph_on _,(Reads.allOf num (p := p) (R := R) read U).mp ?_⟩
  refine U.mono U.top (le_iInf fun n => le_of_points fun V _ => (read _ V).mpr ?_)
  refine ⟨_,V.num_mem _,V.width_entry h n,(V.slot_iff _ _ _).mpr ?_⟩
  exact V.mono V.top ((hv.1 n).ge.trans (iSup_mono (slot_le hv n)))

def repairSlots (h : ℕ → ℕ) (s : Name B) (n : ℕ) (j : NatSlot h n) :=
  (slotRegion h s ⊓ slotEvent h s n j) ⊔
  ((slotRegion h s)ᶜ ⊓ checkName B (fun i => (⟨∅,by simp⟩ : NatSlot h i)) n j)

theorem repair_valid (h : ℕ → ℕ) (s : Name B) : PartitionName (repairSlots h s) := by
  let empty := fun i => (⟨∅,by simp⟩ : NatSlot h i)
  have h0 : PartitionName (checkName B empty) := check_partition _
  constructor
  · intro n
    refine top_unique (le_of_points fun V _ => ?_)
    by_cases hv : V.holds (slotRegion h s)
    · obtain ⟨k,_,hk,slot⟩ := ((slot_reads h s V).mp hv).2 _ (V.num_mem n)
      have fn := V.graph_function (show PartitionName (checkName B h) from check_partition _)
      have e := fn.1.2 _ _ _ hk (V.width_entry h n)
      rw [e] at slot
      have hit := (V.slot_iff s h n).mp slot
      exact V.mono ((V.inf _ _).mpr ⟨hv,hit⟩) (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_left)
    · have hit : V.holds (⨆ j, checkName B empty n j) := (h0.1 n).symm ▸ V.top
      exact V.mono ((V.inf _ _).mpr ⟨(V.compl _).mpr hv,hit⟩)
        (by rw [inf_iSup_eq]; exact iSup_mono fun _ => le_sup_right)
  · intro n i j ne
    refine bot_unique (le_of_points fun V hv => ?_)
    simp only [repairSlots,V.inf,V.sup,V.compl] at hv
    rcases hv with ⟨⟨p,a⟩|⟨p,a⟩,⟨q,b⟩|⟨q,b⟩⟩
    · exact V.mono ((V.inf _ _).mpr ⟨a,b⟩) (slot_disjoint _ _ _ _ _ ne).le
    · exact (q p).elim
    · exact (p q).elim
    · exact V.mono ((V.inf _ _).mpr ⟨a,b⟩) (h0.2 n i j ne).le

end InfinitaryCombinatorics.Forcing.Boolean

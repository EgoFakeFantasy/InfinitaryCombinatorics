import InfinitaryCombinatorics.MAD.CompactPartitionLarge
import InfinitaryCombinatorics.MAD.SupportThreshold

/-!
# Many labels have continuum many witnesses

Below continuum, a partition into uncountably many Fσ pieces must have
at least 𝔞_T uncountable pieces. Apply this to the component partition.
Its fibers of labels are countable, so in each large component some label
occurs uncountably often. Its Gδ hit set contains a copy of Cantor space.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

variable {P E : Type} [TopologicalSpace P] [PolishSpace P]

theorem compactPartitionNumber_le_many_fibers (q : P → E)
    (hf : ∀ e, IsFσSet {p | q p = e}) (hu : ¬ (range q).Countable) (size : #E < 𝔠) :
    compactPartitionNumber ≤ #{e | ¬ {p | q p = e}.Countable} := by
  obtain ⟨d,hd,inj,sep⟩ := exists_continuous_injOn_finite_codes q hu
  obtain ⟨K,hk,disj,cov,thin⟩ := compactPartition_of_fsigma_fibers (q ∘ d)
    (fun e => (hf e).preimage hd) sep
  have small : #(E × ℕ) < 𝔠 := by
    rw [mk_prod,lift_id,lift_id,mk_nat]
    exact Cardinal.mul_lt_of_lt aleph0_le_continuum size aleph0_lt_continuum
  have lower := compactPartitionNumber_le_uncountable K hk disj cov small
  let L := {e | ¬ {p | q p = e}.Countable}
  have sub : {i | ¬ (K i).Countable} ⊆ L ×ˢ (Set.univ : Set ℕ) := by
    rintro ⟨e,n⟩ h
    exact ⟨fun hc => h (thin e (hc.preimage inj) n),mem_univ _⟩
  have uncountable := aleph0_lt_boundingNumber.trans_le
    (bounding_le_dominating.trans dominatingNumber_le_compactPartitionNumber)
  let f (a : {i | ¬ (K i).Countable}) : L × ℕ := (⟨a.val.1,(sub a.property).1⟩,a.val.2)
  have hinj : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (fun x : L × ℕ => (x.1.val,x.2)) h)
  have bound := lower.trans (mk_le_of_injective hinj)
  rw [mk_prod,lift_id,lift_id,mk_nat] at bound
  exact le_of_not_gt fun h =>
    (Cardinal.mul_lt_of_lt uncountable.le h uncountable).not_ge bound

/-- A label with a Cantor family of distinct witnessing parameters. -/
def CantorWitnesses (S : P → Set E) (e : E) : Prop :=
  ∃ d : (ℕ → Bool) → P, Continuous d ∧ Function.Injective d ∧ ∀ x, e ∈ S (d x)

theorem cantorWitnesses_of_uncountable (S : P → Set E) {e : E}
    (hh : IsGδ {p | e ∈ S p}) (hu : ¬ {p | e ∈ S p}.Countable) :
    CantorWitnesses S e := by
  let T := {p | e ∈ S p}
  have : PolishSpace T := hh.polishSpace
  have many : ¬ (range (Subtype.val : T → P)).Countable := by
    rw [Subtype.range_val]
    exact hu
  obtain ⟨d,hd,inj,_⟩ := exists_continuous_injOn_finite_codes _ many
  exact ⟨fun x => (d x).val,continuous_subtypeVal.comp hd,Subtype.val_injective.comp inj,
    fun x => (d x).property⟩

theorem compactPartitionNumber_le_cantorWitnesses (S : P → Set E)
    (hfin : ∀ p, (S p).Finite) (hh : ∀ e, IsGδ {p | e ∈ S p})
    (hf : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hu : ¬ (⋃ p, S p).Countable) (size : #(⋃ p, S p) < 𝔠) :
    compactPartitionNumber ≤ #{e | CantorWitnesses S e} := by
  obtain ⟨F,T,fin,gt,many,deg⟩ := support_local S hfin hh hu
  obtain ⟨U,I,hU,hI,q,surj,reg,r,count,label⟩ := support_partition_exact S hfin hf fin gt many deg
  have : PolishSpace U := hU.polishSpace
  have small : #I < 𝔠 := by
    rw [hI]
    refine (mk_le_mk_of_subset ?_).trans_lt size
    intro e he
    obtain ⟨x,_,h⟩ := mem_iUnion₂.mp he
    exact mem_iUnion.mpr ⟨x,h.1⟩
  have big : ¬ (range q).Countable := by
    rw [surj.range_eq]
    intro c
    exact many (le_aleph0_iff_set_countable.mp (hI.ge.trans
      (countable_coe_iff.mp (countable_univ_iff.mp c)).le_aleph0))
  have lower := compactPartitionNumber_le_many_fibers q reg big small
  let W := {e | CantorWitnesses S e}
  have sub : Subtype.val '' {i | ¬ {p | q p = i}.Countable} ⊆ r '' W := by
    rintro _ ⟨i,hi,rfl⟩
    by_contra miss
    have thin (e : E) (h : r e = i.val) : {p : U | e ∈ S p.val}.Countable := by
      have c : {p | e ∈ S p}.Countable := by
        by_contra un
        exact miss ⟨e,cantorWitnesses_of_uncountable S (hh e) un,h⟩
      exact c.preimage Subtype.val_injective
    apply hi
    apply ((count i.val).biUnion thin).mono
    intro p hp
    obtain ⟨e,he,v⟩ := label p
    exact mem_iUnion₂.mpr ⟨e,v.trans (congrArg Subtype.val (show q p = i from hp)),he.1⟩
  have le := mk_le_mk_of_subset sub
  rw [mk_image_eq_of_injOn _ _ Subtype.val_injective.injOn] at le
  exact lower.trans (le.trans mk_image_le)

end InfinitaryCombinatorics.MADTheory

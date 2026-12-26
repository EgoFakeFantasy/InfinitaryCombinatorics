import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.KatetovMaximal
import InfinitaryCombinatorics.MAD.EDAnalytic

/-!
# Simon's partitionable restriction

P. Simon, *A compact Fréchet space whose square is not Fréchet*
(1980), theorem pp. 751–752 and remark p. 753. See also Hrušák,
*Almost disjoint families and topology*, Theorem 46. We retain
the original carrier of the trace, and get both colors on each
positive subset of the witness.
-/
namespace InfinitaryCombinatorics.MADTheory.Simon
open Set Cardinal
variable {A : Set (Set ℕ)} {s t : Set ℕ}

/-- Membership in a single coordinate splits the active traces on every
positive subset of s. The coordinate need not belong to s: it codes an
original member, not just the trace of that member. -/
def SplitsBelow (A : Set (Set ℕ)) (s : Set ℕ) (n : ℕ) : Prop :=
  ∀ t ⊆ s, ¬ InIdeal A t →
    ∃ a ∈ traces A t, ∃ b ∈ traces A t, n ∈ a ∧ n ∉ b

theorem infinite_traces (hm : MAD A) (hs : ¬ InIdeal A s) :
    (traces A s).Infinite := by
  intro hf
  haveI := hf.to_subtype
  obtain ⟨b,_,hi,ho⟩ := escape_of_small_traces hm.1.2 hs
    ((mk_lt_aleph0 _).trans_le aleph0_le_almostDisjointnessNumber)
  obtain ⟨a,ha,hh⟩ := hm.2 b hi
  exact hh (ho _ ha)

private theorem traces_mono (h : AlmostSubset t s) : traces A t ⊆ traces A s := by
  rintro a ⟨ha,hi⟩
  refine ⟨ha,(hi.diff h).mono ?_⟩
  rintro n ⟨⟨hnt,hna⟩,hn⟩
  exact ⟨Classical.byContradiction (fun hs => hn ⟨hnt,hs⟩),hna⟩

/-- The positive set can be required to refine any given positive set. -/
theorem exists_split_below (hm : MAD A) (hs : ¬ InIdeal A s) :
    ∃ t ⊆ s, ¬ InIdeal A t ∧ ∃ n, SplitsBelow A t n := by
  classical
  by_contra bad
  let H := {t : Set ℕ | t ⊆ s ∧ ¬ InIdeal A t}
  have step (n : ℕ) (x : H) :
      ∃ y : H, y.val ⊆ x.val ∧
        ∀ a ∈ traces A y.val, ∀ b ∈ traces A y.val, n ∈ a → n ∈ b := by
    by_contra hn
    refine bad ⟨x,x.property.1,x.property.2,n,fun t ht hp => ?_⟩
    by_contra no
    apply hn
    refine ⟨⟨t,ht.trans x.property.1,hp⟩,ht,?_⟩
    intro a ha b hb hna
    exact Classical.byContradiction (fun hnb => no ⟨a,ha,b,hb,hna,hnb⟩)
  choose f hf h using step
  let X : ℕ → H := Nat.rec ⟨s,Subset.rfl,hs⟩ f
  have hd : Antitone (fun n => (X n).val) := antitone_nat_of_succ_le fun n => hf n (X n)
  obtain ⟨Y,hy,he⟩ := positive_diagonal hm.1.2 hd (fun n => (X n).property.2)
  obtain ⟨a,ha,b,hb,hne⟩ := (infinite_traces hm hy).nontrivial
  apply hne
  ext n
  have ha' : a ∈ traces A (f n (X n)).val := traces_mono (he (n+1)) ha
  have hb' : b ∈ traces A (f n (X n)).val := traces_mono (he (n+1)) hb
  exact ⟨h n _ a ha' b hb',h n _ b hb' a ha'⟩

/-- To test a subfamily, it suffices to split only positive sets of the
larger ideal. A small set of the larger ideal may still be positive for
the subfamily, so it is handled separately. -/
theorem nowhere_of_complement_hits {X : Type*} {F D : Set (Set X)}
    (ad : ADFamily F) (sub : D ⊆ F)
    (hits : ∀ y, ¬ InIdeal F y → ∃ a ∈ F, a ∉ D ∧ (y ∩ a).Infinite) :
    NowhereMAD D := by
  classical
  refine ⟨ad.mono sub,fun y hy => ?_⟩
  have ho : ∃ a ∈ F, a ∉ D ∧ (y ∩ a).Infinite := by
    by_cases h : InIdeal F y
    · obtain ⟨E,he,hef,hsmall⟩ := h
      by_contra hn
      have hf : (⋃ a ∈ E \ D, y ∩ a).Finite :=
        (he.diff).biUnion fun a ha => not_infinite.mp
          (fun hi => hn ⟨a,hef ha.1,ha.2,hi⟩)
      refine hy ⟨E ∩ D,he.subset inter_subset_left,inter_subset_right,
        (hsmall.union hf).subset ?_⟩
      rintro n ⟨hny,hout⟩
      by_cases e : n ∈ ⋃ a ∈ E, a
      · obtain ⟨a,ha,hna⟩ := mem_iUnion₂.mp e
        exact Or.inr (mem_iUnion₂.mpr ⟨a,⟨ha,fun h => hout
          (mem_iUnion₂.mpr ⟨a,⟨ha,h⟩,hna⟩)⟩,hny,hna⟩)
      · exact Or.inl ⟨hny,e⟩
    · exact hits y h
  obtain ⟨a,ha,out,hi⟩ := ho
  refine ⟨_,inter_subset_left,hi,fun b hb =>
    (ad.2 _ ha _ (sub hb) (fun e => out (e ▸ hb))).subset ?_⟩
  exact fun _ hx => ⟨hx.1.2,hx.2⟩

/-- The left color is defined before restriction; distinct original
members cannot have the same infinite trace. -/
def left (A : Set (Set ℕ)) (s : Set ℕ) (n : ℕ) : Set (Set s) :=
  traceFamily {a ∈ A | n ∈ a} s

theorem left_subset (A : Set (Set ℕ)) (s : Set ℕ) (n : ℕ) :
    left A s n ⊆ traceFamily A s := by
  rintro _ ⟨hi,a,ha,rfl⟩
  exact ⟨hi,a,ha.1,rfl⟩

theorem SplitsBelow.partition {n : ℕ} (h : SplitsBelow A s n) (ha : ADFamily A) :
    NowhereMAD (left A s n) ∧ NowhereMAD (traceFamily A s \ left A s n) := by
  classical
  have both (u : Set s) (hu : ¬ InIdeal (traceFamily A s) u) :
      (∃ a ∈ left A s n, (u ∩ a).Infinite) ∧
      (∃ b ∈ traceFamily A s, b ∉ left A s n ∧ (u ∩ b).Infinite) := by
    have hp : ¬ InIdeal A (Subtype.val '' u) := fun h => hu (traceFamily_ideal.mpr h)
    obtain ⟨a,⟨ha',hia⟩,b,⟨hb',hib⟩,hna,hnb⟩ :=
      h (Subtype.val '' u) (fun _ ⟨x,_,e⟩ => e ▸ x.property) hp
    have hi (a : Set ℕ) (hh : (Subtype.val '' u ∩ a).Infinite) :
        (u ∩ Subtype.val ⁻¹' a).Infinite :=
      Infinite.of_image Subtype.val (by rwa [image_inter_preimage])
    have hb : (u ∩ Subtype.val ⁻¹' b).Infinite := hi b hib
    refine ⟨⟨_,⟨(hi a hia).mono inter_subset_right,a,⟨ha',hna⟩,rfl⟩,hi a hia⟩,
      _,⟨hb.mono inter_subset_right,b,hb',rfl⟩,?_,hb⟩
    rintro ⟨hbi,c,⟨hc,hnc⟩,eq⟩
    apply hbi
    have ne : b ≠ c := fun e => hnb (e ▸ hnc)
    have hf := (ha.2 b hb' c hc ne).preimage
      (f := (Subtype.val : s → ℕ)) Subtype.val_injective.injOn
    exact hf.subset fun x hx => ⟨hx,(show x ∈ Subtype.val ⁻¹' c from eq ▸ hx)⟩
  have ad := traceFamily_ad ha s
  refine ⟨nowhere_of_complement_hits ad (left_subset A s n) (fun u hu => (both u hu).2),
    nowhere_of_complement_hits ad diff_subset ?_⟩
  intro u hu
  obtain ⟨a,hat,hia⟩ := (both u hu).1
  exact ⟨a,left_subset A s n hat,fun h => h.2 hat,hia⟩

/-- Simon's remark, with an arbitrary positive start and the actual
trace carrier. The family need not itself be partitionable on ω. -/
theorem partitionable_restriction (hm : MAD A) (hs : ¬ InIdeal A s) :
    ∃ t ⊆ s, ¬ InIdeal A t ∧ MAD (traceFamily A t) ∧
    ∃ D E : Set (Set t), Disjoint D E ∧ D ∪ E = traceFamily A t ∧
      NowhereMAD D ∧ NowhereMAD E := by
  obtain ⟨t,ht,hp,n,hn⟩ := exists_split_below hm hs
  refine ⟨t,ht,hp,traceFamily_mad hm hp,left A t n,traceFamily A t \ left A t n,
    Set.disjoint_left.mpr (fun _ h1 h2 => h2.2 h1),?_,hn.partition hm.1.2⟩
  exact Subset.antisymm (union_subset (left_subset A t n) diff_subset) (fun a ha =>
    or_iff_not_imp_left.mpr (fun hn => ⟨ha,hn⟩))

/-- Simon's partitionable MAD on the natural numbers, in ZFC. -/
theorem exists_partitioned_mad :
    ∃ D E : Set (Set ℕ), Disjoint D E ∧ MAD (D ∪ E) ∧ NowhereMAD D ∧ NowhereMAD E := by
  obtain ⟨A,hm,_⟩ := exists_minimum_mad_nat
  obtain ⟨t,_,hp,ht,D,E,hd,he,hD,hE⟩ :=
    partitionable_restriction hm (ideal_proper_of_infinite_ad hm.1)
  have hi : t.Infinite := fun h => hp (inIdeal_of_finite A h)
  obtain ⟨g,hg⟩ := Function.Embedding.schroeder_bernstein
    (Subtype.val_injective (p := fun n => n ∈ t)) (hi.natEmbedding _).injective
  let e : t ≃ ℕ := Equiv.ofBijective g hg
  refine ⟨relabel e D,relabel e E,?_,?_,nowhereMAD_image_of_equiv e hD,
    nowhereMAD_image_of_equiv e hE⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,eq⟩
    exact Set.disjoint_left.mp hd ha (e.injective.image_injective eq ▸ hb)
  · unfold relabel
    rw [← image_union,he]
    exact relabel_mad e ht

end InfinitaryCombinatorics.MADTheory.Simon

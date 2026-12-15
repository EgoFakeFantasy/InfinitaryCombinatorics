import InfinitaryCombinatorics.Forcing.PartitionMADPromise
import InfinitaryCombinatorics.MAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.WeakTightTest

/-!
# The generated ideal in the partition model

BGHR Proposition 82. Its Boolean smallness table is exactly the
finite-support formula. A set not already covered in a condition can
be split into countably many positives at a single strengthening.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set Cardinal Invariants MADTheory

noncomputable def small (b : Set ℕ) : Algebra :=
  ⨆ t : {t : Condition // InIdeal t.family b}, cone t.val

variable {p q : Condition} {X : Set ℕ}

theorem small_of_mem (h : InIdeal p.family X) : cone p ≤ small X :=
  le_iSup_of_le (⟨p,h⟩ : {t : Condition // InIdeal t.family X}) le_rfl

theorem realize_small (h : cone p ≤ small X) : ∃ q ≤ p, InIdeal q.family X := by
  obtain ⟨r,rp,t,rt⟩ := cone_le_iSup_iff.mp h p le_rfl
  obtain ⟨q,qr,qt⟩ := cone_compat.mp (show cone r ⊓ cone t.val ≠ ⊥ from
    fun e => cone_pos r (bot_unique ((le_inf le_rfl rt).trans_eq e)))
  exact ⟨q,qr.trans rp,ideal_grow qt.1 t.property⟩

theorem realize_support {F : Set (Set ℕ)} (fin : F.Finite)
    (m : ∀ a ∈ F, cone p ≤ member a) : ∃ q ≤ p, F ⊆ q.family := by
  induction F,fin using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,empty_subset _⟩
  | @insert a F _ _ ih =>
    obtain ⟨s,sp,t,st⟩ := cone_le_iSup_iff.mp (m a (mem_insert _ _)) p le_rfl
    obtain ⟨r,rs,rt⟩ := cone_compat.mp (show cone s ⊓ cone t.val ≠ ⊥ from
      fun e => cone_pos s (bot_unique ((le_inf le_rfl st).trans_eq e)))
    have rp := rs.trans sp
    obtain ⟨q,qr,h⟩ := ih fun b hb =>
      (cone_mono rp).trans (m b (mem_insert_of_mem _ hb))
    exact ⟨q,qr.trans rp,insert_subset (qr.1 (rt.1 t.property)) h⟩

theorem small_eq (b : Set ℕ) :
    small b = ⨆ F : {F : Set (Set ℕ) // F.Finite ∧ AlmostSubset b (⋃ a ∈ F, a)},
      ⨅ a ∈ F.val, member a := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨p,F,hf,sub,le⟩
    exact le_iSup_of_le ⟨F,hf,le⟩ (le_iInf fun _ => le_iInf fun m => member_of_mem (sub m))
  refine iSup_le fun F => ?_
  apply Heyting.Regular.coe_le_coe.mp
  intro p hp
  apply cone_le.mp
  refine cone_le_of_dense fun r rp => ?_
  have h : cone r ≤ ⨅ a ∈ F.val, member a := (cone_mono rp).trans (cone_le.mpr hp)
  obtain ⟨q,qr,u⟩ := realize_support F.property.1 fun a m => h.trans (iInf₂_le a m)
  exact ⟨q,qr,small_of_mem ⟨_,F.property.1,u,F.property.2⟩⟩

theorem pos_of_traces (hi : (traces p.family X).Infinite) : Pos small p X := by
  refine pos_iff.mpr fun r l sm => ?_
  obtain ⟨t,tr,h⟩ := realize_small sm
  exact hi ((ideal_traces_finite t.ad h).subset fun _ m => ⟨(tr.trans l).1 m.1,m.2⟩)

theorem grow_rows (h : ¬ InIdeal p.family X) :
    ∃ q ≤ p, ∃ Y : ℕ → Set ℕ, (∀ i, Y i ⊆ X ∧ Pos small q (Y i)) ∧
      Pairwise (fun i j => Disjoint (Y i) (Y j)) := by
  obtain ⟨b,sb,hb,ho⟩ := MADTheory.small_escape p.ad h
    ((le_aleph0_iff_set_countable.mpr p.count).trans_lt
      (aleph0_lt_boundingNumber.trans_le boundingNumber_le_almostDisjointnessNumber))
  obtain ⟨a,sa,ha,tr⟩ := simple_rows hb p.parts p.countParts
  let u := Nat.nth a.Mem
  have hu : Function.Injective u := (Nat.nth_strictMono (p := a.Mem) ha).injective
  let A (i : ℕ) := range fun j => u (Nat.pair i j)
  have sub (i) : A i ⊆ a := by
    rintro _ ⟨j,rfl⟩
    exact Nat.nth_mem_of_infinite (p := a.Mem) ha _
  have inf (i) : (A i).Infinite := infinite_range_of_injective
    (fun _ _ e => (Nat.pair_eq_pair.mp (hu e)).2)
  have dis : Pairwise fun i j => Disjoint (A i) (A j) := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨r,rfl⟩ ⟨s,e⟩
    exact ne (Nat.pair_eq_pair.mp (hu e.symm)).1
  have old (i) (c) (m : c ∈ p.family) : (A i ∩ c).Finite :=
    (ho c m).subset (inter_subset_inter ((sub i).trans sa) Subset.rfl)
  have ad : ADFamily (p.family ∪ range A) := by
    constructor
    · rintro _ (m | ⟨i,rfl⟩)
      · exact p.ad.1 _ m
      exact inf i
    rintro _ (m | ⟨i,rfl⟩) _ (n | ⟨j,rfl⟩) ne
    · exact p.ad.2 _ m _ n ne
    · rw [inter_comm]; exact old _ _ m
    · exact old _ _ n
    exact finite_empty.subset fun _ z =>
      (disjoint_left.mp (dis (fun e => ne (congrArg A e))) z.1 z.2).elim
  let q : Condition := ⟨_,p.parts,p.count.union (countable_range A),p.countParts,ad⟩
  have l : q ≤ p := by
    refine ⟨subset_union_left,Subset.rfl,fun _ m n => (n m).elim,?_⟩
    intro c m ne D hd
    obtain ⟨i,rfl⟩ := m.resolve_left ne
    exact (tr D hd).subset fun _ h => h.mono (inter_subset_inter (sub i) Subset.rfl)
  let Y (i : ℕ) := ⋃ j, A (Nat.pair i j)
  have inj : Function.Injective A := by
    intro i j e
    obtain ⟨n,m⟩ := (inf i).nonempty
    exact by_contra fun ne => disjoint_left.mp (dis ne) m (e ▸ m)
  refine ⟨q,l,Y,fun i => ⟨?_,pos_of_traces ?_⟩,?_⟩
  · exact iUnion_subset fun _ => (sub _).trans (sa.trans sb)
  · refine (infinite_range_of_injective (f := fun j => A (Nat.pair i j)) (fun _ _ e =>
      (Nat.pair_eq_pair.mp (inj e)).2)).mono ?_
    rintro _ ⟨j,rfl⟩
    exact ⟨Or.inr (mem_range_self _),(inf _).mono fun _ m => ⟨mem_iUnion.mpr ⟨j,m⟩,m⟩⟩
  intro i j ne
  refine disjoint_left.mpr fun _ x y => ?_
  obtain ⟨k,hk⟩ := mem_iUnion.mp x
  obtain ⟨n,hn⟩ := mem_iUnion.mp y
  exact disjoint_left.mp (dis fun e => ne (Nat.pair_eq_pair.mp e).1) hk hn

theorem small_iff : cone p ≤ small X ↔ InIdeal p.family X := by
  refine ⟨fun m => ?_,small_of_mem⟩
  by_contra h
  obtain ⟨q,l,_,rows,_⟩ := grow_rows h
  obtain ⟨t,tq,sm⟩ := realize_small ((cone_mono l).trans m)
  exact ((rows 0).2.mono tq).not_small (small_of_mem (sm.mono (rows 0).1))

theorem valid_small (hi : p.family.Infinite) : Valid small p := by
  refine ⟨fun _ f => small_of_mem (inIdeal_of_finite _ f),?_,?_,?_,fun {_} _ {_} m =>
    small_of_mem (inIdeal_of_mem m)⟩
  · intro a b h
    apply Heyting.Regular.coe_le_coe.mp
    intro r hr
    apply cone_le.mp
    have t : cone r ≤ cone p ⊓ small b := cone_le.mpr hr
    exact small_of_mem (small_iff.mp (t.trans inf_le_right) |>.mono h)
  · intro a b
    apply Heyting.Regular.coe_le_coe.mp
    intro r hr
    apply cone_le.mp
    have t : cone r ≤ cone p ⊓ (small a ⊓ small b) := cone_le.mpr hr
    exact small_of_mem ((small_iff.mp (t.trans (inf_le_right.trans inf_le_left))).union
      (small_iff.mp (t.trans (inf_le_right.trans inf_le_right))))
  exact pos_iff.mpr fun r l e => ideal_proper_of_infinite_ad
    ⟨hi.mono l.1,r.ad⟩ (small_iff.mp e)

theorem pPositive_small : PPositiveAt small p := by
  intro q _ X dec pos
  obtain ⟨Y,hy,sub⟩ := positive_diagonal q.ad dec
    (fun i e => (pos i).not_small (small_of_mem e))
  obtain ⟨r,k,_,rows,_⟩ := grow_rows hy
  exact ⟨r,k,_,(rows 0).2,fun n => (almostSubset_of_subset (rows 0).1).trans (sub n)⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# The generic MAD has no weakly tight restriction

BGHR, arXiv:2206.14936, Proposition 82. The sequence consists of
actual subsets of the given positive set. A candidate with infinitely
many infinite traces is ruled out already if its smallness is
compatible with the condition. This includes finite unions with finite
error of future generators, not just the members currently present.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory
variable {p q : Condition} {X b : Set ℕ} {Y : ℕ → Set ℕ} {C : RowPartition.Part}

/-- Passage from individual members to their ideal is a finite operation. -/
theorem trace_of_small {A : Set (Set ℕ)} (tr : ∀ a ∈ A, FiniteRowTrace Y a)
    (hb : InIdeal A b) : FiniteRowTrace Y b := by
  obtain ⟨F,hf,sub,cover⟩ := hb
  refine (hf.biUnion (t := fun a => {i | (a ∩ Y i).Infinite}) fun a m =>
    tr _ (sub m)).subset ?_
  intro i hi
  by_contra avoid
  have fin : (⋃ a ∈ F, a ∩ Y i).Finite := hf.biUnion fun a m =>
    not_infinite.mp (fun e => avoid (mem_iUnion₂.mpr ⟨a,m,e⟩))
  apply hi
  refine (cover.union fin).subset fun n hn => ?_
  by_cases m : n ∈ ⋃ a ∈ F, a
  · obtain ⟨a,ha,e⟩ := mem_iUnion₂.mp m
    exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,e,hn.2⟩)
  exact Or.inl ⟨hn.1,m⟩

theorem Promised.small_trace (h : Promised p C) (hb : cone p ⊓ small b ≠ ⊥) :
    FiniteRowTrace C.row b := by
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := cone_dense.2 _ hb
  obtain ⟨t,ts,tp⟩ := cone_compat.mp (show cone s ⊓ cone p ≠ ⊥ from fun e =>
    cone_pos s (bot_unique ((le_inf le_rfl (hs.trans inf_le_left)).trans_eq e)))
  exact trace_of_small (h.trace_below tp)
    (small_iff.mp ((cone_mono ts).trans (hs.trans inf_le_right)))

/-- Rows below X refute weak tightness there. -/
structure BadRows (p : Condition) (X : Set ℕ) (Y : ℕ → Set ℕ) : Prop where
  sub : ∀ i, Y i ⊆ X
  pos : ∀ i, Pos small p (Y i)
  dis : Pairwise fun i j => Disjoint (Y i) (Y j)
  trace : ∀ b, cone p ⊓ small b ≠ ⊥ → FiniteRowTrace Y b

theorem BadRows.below (h : BadRows p X Y) (l : q ≤ p) : BadRows q X Y :=
  ⟨h.sub,fun i => (h.pos i).mono l,h.dis, fun b hb => h.trace b (fun e =>
    hb (bot_unique ((inf_le_inf_right _ (cone_mono l)).trans_eq e)))⟩

theorem bad_rows (hp : p.family.Infinite) (hx : Pos small p X) :
    ∃ r ≤ p, ∃ Y, BadRows r X Y := by
  obtain ⟨s,sp,_,rows,dis⟩ := grow_rows (fun e : InIdeal p.family X =>
    hx.not_small (small_of_mem e))
  have h := valid_small hp
  obtain ⟨r,rs,w,_,C,prom,good⟩ := pPositive_small.promise h sp
    (fun i => (rows i).2) dis
  let Y (i : ℕ) := C.row i ∩ X
  refine ⟨r,rs.trans sp,Y,fun _ => inter_subset_right,fun i => ?_,
    fun i j ne => (C.dis ne).mono inter_subset_left inter_subset_left,fun b hb => ?_⟩
  · refine h.mono_almost (rs.trans sp) (good i).2 ((good i).1.subset ?_)
    exact fun _ z => ⟨z.1,fun m => z.2 ⟨z.1,(rows _).1 m⟩⟩
  exact (prom.small_trace hb).subset fun _ hit =>
    hit.mono (inter_subset_inter Subset.rfl inter_subset_left)

/-- The weak-tightness test for a fixed restriction in the extension. -/
def WeakAt (p : Condition) (X : Set ℕ) : Prop :=
  ∀ q ≤ p, ∀ Y : ℕ → Set ℕ, (∀ i, Y i ⊆ X ∧ Pos small q (Y i)) →
    ∃ r ≤ q, ∃ b, cone r ≤ small b ∧ {i | (Y i ∩ b).Infinite}.Infinite

theorem not_weak (hp : p.family.Infinite) (hx : Pos small p X) : ¬ WeakAt p X := by
  intro w
  obtain ⟨q,qp,Y,h⟩ := bad_rows hp hx
  obtain ⟨r,rq,b,hb,inf⟩ := w q qp Y (fun i => ⟨h.sub i,h.pos i⟩)
  have trace := h.trace b (fun e =>
    cone_pos r (bot_unique ((le_inf (cone_mono rq) hb).trans_eq e)))
  exact inf (trace.subset fun i hi => by change (b ∩ Y i).Infinite; rw [inter_comm]; exact hi)

end InfinitaryCombinatorics.Forcing.PartitionMAD

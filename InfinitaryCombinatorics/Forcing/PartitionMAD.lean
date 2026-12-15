import InfinitaryCombinatorics.MAD.DirectedPartition
import InfinitaryCombinatorics.Forcing.Closed
import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# The partition-promise forcing

Brendle–Guzmán–Hrušák–Raghavan, Definition 76 and Lemma 77. Finite
conditions and even finite covers are admitted. The promises have to
hold only for a new object against all the old partitions, but are
retained in a countable fusion.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory MADTheory.RowPartition

structure Condition where
  family : Set (Set ℕ)
  parts : Set RowPartition.Part
  count : family.Countable
  countParts : parts.Countable
  ad : ADFamily family

def Below (p q : Condition) : Prop :=
  q.family ⊆ p.family ∧ q.parts ⊆ p.parts ∧
  (∀ C ∈ p.parts, C ∉ q.parts → ∀ D ∈ q.parts, MADTheory.RowPartition.Arrow C D) ∧
  ∀ a ∈ p.family, a ∉ q.family → ∀ D ∈ q.parts, FiniteRowTrace D.row a

variable {p q r : Condition}

theorem Below.trans (h : Below p q) (g : Below q r) : Below p r := by
  refine ⟨g.1.trans h.1,g.2.1.trans h.2.1,?_,?_⟩
  · intro C hc hcr D hd
    by_cases e : C ∈ q.parts
    · exact g.2.2.1 C e hcr D hd
    exact h.2.2.1 C hc e D (g.2.1 hd)
  intro a ha har D hd
  by_cases e : a ∈ q.family
  · exact g.2.2.2 a e har D hd
  exact h.2.2.2 a ha e D (g.2.1 hd)

instance : Preorder Condition where
  le := Below
  le_refl _ := ⟨Subset.rfl,Subset.rfl,fun _ h e => (e h).elim,fun _ h e => (e h).elim⟩
  le_trans _ _ _ := Below.trans

theorem add_member {a : Set ℕ} (ha : a.Infinite) (ho : a ∈ Orthogonal p.family)
    (tr : ∀ D ∈ p.parts, FiniteRowTrace D.row a) :
    ∃ q ≤ p, a ∈ q.family := by
  let q : Condition := ⟨insert a p.family,p.parts,p.count.insert _,p.countParts,
    ad_insert_orthogonal p.ad ha ho⟩
  refine ⟨q,⟨subset_insert _ _,Subset.rfl,fun _ h e => (e h).elim,?_⟩,mem_insert _ _⟩
  intro b hb n
  rw [(mem_insert_iff.mp hb).resolve_right n]
  exact tr

theorem add_part {C : RowPartition.Part}
    (arr : ∀ D ∈ p.parts, MADTheory.RowPartition.Arrow C D) :
    ∃ q ≤ p, q.parts = insert C p.parts ∧ q.family = p.family := by
  let q : Condition := ⟨p.family,insert C p.parts,p.count,p.countParts.insert _,p.ad⟩
  refine ⟨q,⟨Subset.rfl,subset_insert _ _,?_,fun _ h e => (e h).elim⟩,rfl,rfl⟩
  intro D hd n
  rw [(mem_insert_iff.mp hd).resolve_right n]
  exact arr

theorem fusion {f : ℕ → Condition} (hf : Antitone f) :
    ∃ p, (∀ n, p ≤ f n) ∧ p.family = ⋃ n, (f n).family ∧ p.parts = ⋃ n, (f n).parts := by
  have ad : ADFamily (⋃ n, (f n).family) := by
    constructor
    · intro a ha
      obtain ⟨n,m⟩ := mem_iUnion.mp ha
      exact (f n).ad.1 a m
    intro a ha b hb ne
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (f (max i j)).ad.2 _ ((hf (le_max_left _ _)).1 hi)
      _ ((hf (le_max_right _ _)).1 hj) ne
  let r : Condition := ⟨_,⋃ n, (f n).parts,countable_iUnion (fun n => (f n).count),
    countable_iUnion (fun n => (f n).countParts),ad⟩
  refine ⟨r,fun n => ⟨subset_iUnion (fun i => (f i).family) n,
    subset_iUnion (fun i => (f i).parts) n,?_,?_⟩,rfl,rfl⟩
  · intro C hc nc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact (hf (le_max_left n i)).2.2.1 C ((hf (le_max_right n i)).2.1 hi) nc
  intro a ha na
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact (hf (le_max_left n i)).2.2.2 a ((hf (le_max_right n i)).1 hi) na

theorem countablyClosed : CountablyClosed Condition := by
  intro f hf
  obtain ⟨p,hp,_⟩ := fusion hf
  exact ⟨p,hp⟩

abbrev Algebra := Completion Condition

/-- Simultaneously read any countable bit table (including one indexed
by pairs of a row label and a finite set of natural numbers). -/
theorem decide_all {ι : Type} [Countable ι] [Nonempty ι] (p : Condition) (v : ι → Algebra) :
    ∃ q ≤ p, ∀ i, cone q ≤ v i ∨ cone q ≤ (v i)ᶜ := by
  obtain ⟨e,onto⟩ := exists_surjective_nat ι
  let w (i : ℕ) (b : Bool) : Algebra := if b then v (e i) else (v (e i))ᶜ
  have part : PartitionName w := by
    refine ⟨fun i => ?_,fun i a b ne => ?_⟩
    · rw [iSup_bool_eq]
      exact sup_compl_eq_top
    cases a <;> cases b <;> simp_all only [w, Bool.false_eq_true, ite_false, ite_true,
      compl_inf_eq_bot, inf_compl_eq_bot, ne_eq, not_true_eq_false]
  obtain ⟨q,qp,f,dec⟩ := countablyClosed.decides part p
  refine ⟨q,qp,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := onto i
  have h := dec n
  cases he : f n with
  | true => exact Or.inl (by simpa [w, he] using h)
  | false => exact Or.inr (by simpa [w, he] using h)

theorem decide_set (p : Condition) (v : ℕ → Algebra) :
    ∃ q ≤ p, ∃ X : Set ℕ, (∀ n ∈ X, cone q ≤ v n) ∧ ∀ n ∉ X, cone q ≤ (v n)ᶜ := by
  obtain ⟨q,qp,h⟩ := decide_all p v
  exact ⟨q,qp,{n | cone q ≤ v n},fun _ m => m,fun n m => (h n).resolve_left m⟩

set_option maxHeartbeats 600000 in
theorem decide_infinite {v : ℕ → Algebra} (hv : cone p ≤ infiniteValue v) :
    ∃ q ≤ p, ∃ X : Set ℕ, X.Infinite ∧ ∀ n ∈ X, cone q ≤ v n := by
  obtain ⟨q,qp,X,yes,no⟩ := decide_set p v
  refine ⟨q,qp,X,fun fin => ?_,yes⟩
  obtain ⟨k,hk⟩ := fin.bddAbove
  have pos : cone q ≤ ⨆ n ≥ k + 1, v n := (cone_mono qp).trans (hv.trans (iInf_le _ (k+1)))
  obtain ⟨n,hn⟩ := compatible_piece (cone_pos q) pos
  have le : k+1 ≤ n := by
    by_contra bad
    exact hn (by simp [bad])
  have nx : n ∉ X := fun m => (Nat.not_succ_le_self k) (le.trans (hk m))
  have nz : cone q ⊓ v n ≠ ⊥ := by simpa [le] using hn
  exact nz (bot_unique ((inf_le_inf_right (v n) (no n nx)).trans compl_inf_eq_bot.le))

/-- A common thinning in the finite-row ideals of the countably many
old partitions. -/
theorem simple_rows {X : Set ℕ} (hi : X.Infinite) (K : Set RowPartition.Part) (ck : K.Countable) :
    ∃ Y ⊆ X, Y.Infinite ∧ ∀ D ∈ K, FiniteRowTrace D.row Y := by
  let x := Nat.nth X.Mem
  have mx : StrictMono x := Nat.nth_strictMono (p := X.Mem) hi
  choose f hf using fun (D : RowPartition.Part) i => D.cover (x i)
  obtain ⟨w,hw,can⟩ := canon_all _ (ck.image f)
  let g := x ∘ w
  refine ⟨range g,?_,infinite_range_of_injective (mx.injective.comp hw.injective),?_⟩
  · rintro _ ⟨i,rfl⟩
    exact Nat.nth_mem_of_infinite (p := X.Mem) hi _
  intro D hd
  obtain ⟨k,hk⟩ := can _ (mem_image_of_mem _ hd)
  rcases hk with ⟨j,hj⟩ | inj
  · apply D.light (i := j)
    apply ((finite_lt_nat k).image g).subset
    rintro _ ⟨⟨i,rfl⟩,ne⟩
    refine ⟨i,(show i < k from lt_of_not_ge (fun h => ne ?_)),rfl⟩
    exact (hj i h) ▸ hf D (w i)
  refine (finiteRowTrace_iff _).mpr ⟨0,fun j _ => ?_⟩
  have fin : {i | k ≤ i ∧ f D (w i) = j}.Finite := by
    apply Set.Subsingleton.finite
    exact fun _ a _ b => inj a.1 b.1 (a.2.trans b.2.symm)
  apply (((finite_lt_nat k).union fin).image g).subset
  rintro _ ⟨⟨i,rfl⟩,m⟩
  refine ⟨i,or_iff_not_imp_left.mpr fun h => ⟨le_of_not_gt h,?_⟩,rfl⟩
  exact by_contra fun e => disjoint_left.mp (D.dis e) (hf D (w i)) m

theorem dense_hit (p : Condition) {X : Set ℕ} (hx : X.Infinite) :
    ∃ q ≤ p, ∃ a ∈ q.family, (X ∩ a).Infinite := by
  by_cases ho : X ∈ Orthogonal p.family
  · obtain ⟨a,sa,ha,trace⟩ := simple_rows hx p.parts p.countParts
    obtain ⟨q,hq,m⟩ := add_member ha (fun b hb =>
      (ho b hb).subset (inter_subset_inter sa Subset.rfl)) trace
    exact ⟨q,hq,a,m,ha.mono fun _ h => ⟨sa h,h⟩⟩
  by_contra h
  exact ho fun a ha => by_contra fun e => h ⟨p,le_rfl,a,ha,e⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# Maximality in the Boolean completion

Membership is Boolean-valued, as for the library's simpler P-MAD.
The present poset has *additional* promises and its dense hitting
argument must respect them all. Infinitude of the family below
any countably infinite seed is recorded separately.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set MADTheory

noncomputable def member (a : Set ℕ) : Algebra :=
  ⨆ p : {p : Condition // a ∈ p.family}, cone p.val

theorem member_of_mem {p : Condition} {a : Set ℕ} (ha : a ∈ p.family) :
    cone p ≤ member a := le_iSup (fun p : {p : Condition // a ∈ p.family} => cone p.val) ⟨p,ha⟩

theorem finite_out {a : Set ℕ} (ha : a.Finite) : member a = ⊥ :=
  bot_unique (iSup_le fun p => (p.val.ad.1 _ p.property ha).elim)

theorem almost_disjoint {a b : Set ℕ} (ne : a ≠ b)
    (ok : member a ⊓ member b ≠ ⊥) : (a ∩ b).Finite := by
  unfold member at ok
  obtain ⟨p,hp⟩ := compatible_piece (B := Algebra)
    (show (⨆ p : {p : Condition // a ∈ p.family}, cone p.val) ⊓
      (⨆ p : {p : Condition // b ∈ p.family}, cone p.val) ≠ ⊥ from ok)
    (show _ ≤ ⨆ p : {p : Condition // a ∈ p.family}, cone p.val from inf_le_left)
  have pos := fun h => hp (bot_unique ((inf_le_inf_right _ inf_le_right).trans_eq h))
  obtain ⟨q,hq⟩ := compatible_piece (show cone p.val ⊓
    (⨆ q : {q : Condition // b ∈ q.family}, cone q.val) ≠ ⊥ from by
      exact fun e => pos ((inf_comm _ _).trans e)) inf_le_right
  have nonzero : cone p.val ⊓ cone q.val ≠ ⊥ :=
    fun h => hq (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq h))
  obtain ⟨r,rp,rq⟩ := cone_compat.mp nonzero
  exact r.ad.2 _ (rp.1 p.property) _ (rq.1 q.property) ne

/-- For an arbitrary name, even if it is infinite only locally. -/
theorem maximal (v : ℕ → Algebra) :
    infiniteValue v ≤ ⨆ a, member a ⊓ meetValue v a := by
  change (infiniteValue v).val ≤ _
  intro p hp
  apply cone_le.mp
  refine cone_le_of_dense fun q qp => ?_
  obtain ⟨r,rq,x,hx,h⟩ := decide_infinite ((cone_mono qp).trans (cone_le.mpr hp))
  obtain ⟨s,sr,a,ha,hit⟩ := dense_hit r hx
  refine ⟨s,sr.trans rq,le_iSup_of_le a (le_inf (member_of_mem ha) ?_)⟩
  refine le_iInf fun m => ?_
  obtain ⟨n,⟨hn,hna⟩,hlt⟩ := hit.exists_gt m
  refine le_iSup_of_le n (le_iSup_of_le hlt.le ?_)
  change cone s ≤ v n ⊓ checkSubset Algebra a n
  exact le_inf ((cone_mono sr).trans (h _ hn)) (by simp [checkSubset,hna])

/-- Infinitude, AD, and the universal maximality test below the same
condition. As in the rest of the library, a MAD family must be infinite. -/
def GenericMADBelow (p : Condition) : Prop :=
  (cone p ≤ ⨆ A : {A : Set (Set ℕ) // A.Infinite}, ⨅ a ∈ A.val, member a) ∧
  (∀ a : Set ℕ, a.Finite → member a = ⊥) ∧
  (∀ a b, a ≠ b → member a ⊓ member b ≠ ⊥ → (a ∩ b).Finite) ∧
  ∀ v : ℕ → Algebra, infiniteValue v ≤ ⨆ a, member a ⊓ meetValue v a

theorem generic_mad {p : Condition} (hp : p.family.Infinite) : GenericMADBelow p :=
  ⟨le_iSup_of_le ⟨p.family,hp⟩ (le_iInf fun _ => le_iInf fun ha => member_of_mem ha),
    fun _ => finite_out,fun _ _ => almost_disjoint,maximal⟩

/-- Preserve any prescribed countably infinite AD seed. -/
theorem seeded {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ p : Condition, p.family = A ∧ p.parts = ∅ ∧ GenericMADBelow p := by
  let p : Condition := ⟨A,∅,hc,countable_empty,ha.2⟩
  exact ⟨p,rfl,rfl,generic_mad ha.1⟩

theorem exists_seed : ∃ p : Condition, p.family.Infinite ∧ GenericMADBelow p := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  obtain ⟨p,eq,_,ok⟩ := seeded ha hc
  exact ⟨p,eq.symm ▸ ha.1,ok⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

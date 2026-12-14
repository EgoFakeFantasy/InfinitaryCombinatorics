import InfinitaryCombinatorics.MAD.OrthogonalRows
import InfinitaryCombinatorics.Forcing.CohenTight
import InfinitaryCombinatorics.MAD.EarlyTraces

/-!
# A single Cohen name destroying every AD extension of a small seed

Guzmán-González, Hrušák, Martínez-Ranero and Ramos-García,
*Generic existence of MAD families*, Theorem 3.2, DOI 10.1017/jsl.2016.54.
We use the repository's actual completion of natural-valued finite
partial functions, not an abstract preservation hypothesis.

Use a sequence of finite Cohen conditions q i, with domain exactly [0,i),
dense in every tail. In the successor rows of each q i place the local
obstruction from Proposition 3.1. A later node lies in at most one of these
rows, making the local families mutually AD. Any one member of any AD
extension must be orthogonal to the local family at all but at most one
node. Hence below every condition we can move to a child missing that
member. The name with Boolean entries cone (q i) is infinite and has
finite intersection with every member of every such extension.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Forcing

namespace CohenGrid
open Forcing.Cohen

/-- One condition of each length, with the full sequence dense in every tail. -/
structure Spanning where
  q : ℕ → Poset ℕ
  dom : ∀ n i, i ∈ support (q n) ↔ i < n
  dense : ∀ p : Poset ℕ, ∀ N : ℕ, ∃ i ≥ N, q i ≤ p

private theorem prefix_condition (p : Poset ℕ) (n : ℕ) :
    ∃ q : Poset ℕ, (∀ i, i ∈ support q ↔ i < n) ∧
      ∀ i k, i < n → (i,k) ∈ Cohen.graph p → (i,k) ∈ Cohen.graph q := by
  classical
  have ex (i : ℕ) : ∃ k, ∀ a, (i,a) ∈ Cohen.graph p → k = a := by
    by_cases h : i ∈ support p
    · obtain ⟨k,e⟩ := mem_support.mp h
      exact ⟨k,fun a h' => assigns p i k a e h'⟩
    exact ⟨0,fun a h' => (h (mem_support.mpr ⟨a,h'⟩)).elim⟩
  choose f hf using ex
  let r := (Finset.range n).image fun i => (i,f i)
  have hmem (i k : ℕ) : (i,k) ∈ r ↔ i < n ∧ f i = k := by
    simp [r]
  have ok : Functional r := fun i a b ha hb =>
    ((hmem i a).mp ha).2.symm.trans ((hmem i b).mp hb).2
  let q : Poset ℕ := OrderDual.toDual ⟨r,ok⟩
  refine ⟨q,fun i => ?_,fun i k h e => (hmem i k).mpr ⟨h,hf i k e⟩⟩
  rw [mem_support]
  exact ⟨fun ⟨k,e⟩ => ((hmem i k).mp e).1,fun h => ⟨f i,(hmem i _).mpr ⟨h,rfl⟩⟩⟩

theorem exists_spanning : Nonempty Spanning := by
  classical
  letI : Countable (Poset ℕ) := inferInstanceAs (Countable {s : Finset (ℕ × ℕ) // Functional s})
  obtain ⟨f,hf⟩ := exists_surjective_nat (Poset ℕ)
  choose q hq he using fun n => prefix_condition (f (Nat.unpair n).1) n
  refine ⟨⟨q,hq,?_⟩⟩
  intro p N
  obtain ⟨k,hk⟩ := hf p
  obtain ⟨m,hm⟩ := Finset.exists_nat_subset_range (support p)
  let i := Nat.pair k (max N m)
  have h : max N m ≤ i := Nat.right_le_pair _ _
  refine ⟨i,(le_max_left _ _).trans h,stronger.mpr ?_⟩
  rintro ⟨j,a⟩ e
  have hj := Finset.mem_range.mp (hm (mem_support.mpr ⟨a,e⟩))
  apply he i j a (hj.trans_le ((le_max_right _ _).trans h))
  simpa only [i,Nat.unpair_pair,hk] using e

namespace Spanning

variable (Q : Spanning)

/-- A row consists of the later indices extending q i with a prescribed
value in coordinate i. All rows together live above the same node. -/
def successors (i k : ℕ) : Set ℕ :=
  {j | Q.q j ≤ Q.q i ∧ (i,k) ∈ Cohen.graph (Q.q j)}

theorem infinite_successors (i k : ℕ) : (Q.successors i k).Infinite := by
  intro hf
  obtain ⟨N,hN⟩ := hf.bddAbove
  obtain ⟨p,hp,he⟩ := add (show i ∉ support (Q.q i) by simp only [Q.dom,lt_self_iff_false,not_false_eq_true]) k
  obtain ⟨j,hj,hr⟩ := Q.dense p (N+1)
  exact hj.not_gt (Nat.lt_succ_of_le (hN (show j ∈ Q.successors i k from
    ⟨hr.trans hp,stronger.mp hr he⟩)))

theorem disjoint_successors (i : ℕ) :
    Pairwise (fun k l => Disjoint (Q.successors i k) (Q.successors i l)) := by
  intro k l ne
  exact Set.disjoint_left.mpr fun j h e => ne (assigns (Q.q j) i k l h.2 e.2)

/-- All successor rows of a later condition that intersect the earlier
node at all do so in the same immediate row. -/
theorem local_overlap {i j : ℕ} (h : i < j) :
    ∃ k, (⋃ a, Q.successors i a) ∩ (⋃ a, Q.successors j a) ⊆ Q.successors i k := by
  obtain ⟨k,hk⟩ := mem_support.mp ((Q.dom j i).mpr h)
  refine ⟨k,fun x hx => ?_⟩
  obtain ⟨_,h₁⟩ := mem_iUnion.mp hx.1
  obtain ⟨_,h₂⟩ := mem_iUnion.mp hx.2
  exact ⟨h₁.1,stronger.mp h₂.1 hk⟩

/-- These are ground-model families; the Boolean part of the proof does
not require a name for the recursion or an enumeration of their union. -/
structure System (A : ℕ → Set (Set ℕ)) : Prop where
  ad : ∀ i, R0.AlmostDisjoint (A i)
  size : ∀ i, #(A i) = boundingNumber
  inside : ∀ i, ∀ a ∈ A i, a ⊆ ⋃ k, Q.successors i k
  small : ∀ i k, Q.successors i k ∈ Orthogonal (A i)
  miss : ∀ i, ∀ s ∈ Orthogonal (A i), ∃ k, Disjoint (Q.successors i k) s

theorem exists_system : ∃ A, Q.System A := by
  choose A ha hs hi ho hm using fun i => TightGrid.local_obstruction
    (le_refl boundingNumber) (bounding_le_dominating.trans dominating_le_continuum)
    (Q.infinite_successors i) (Q.disjoint_successors i)
  exact ⟨A,ha,hs,hi,ho,hm⟩

namespace System
variable {Q} {A : ℕ → Set (Set ℕ)} {a b : Set ℕ} {i j : ℕ}

theorem overlap (H : Q.System A) (h : i < j) (ha : a ∈ A i) (hb : b ∈ A j) :
    (a ∩ b).Finite := by
  obtain ⟨k,hk⟩ := Q.local_overlap h
  apply (H.small i k a ha).subset
  exact fun x hx => ⟨hk ⟨H.inside i a ha hx.1,H.inside j b hb hx.2⟩,hx.1⟩

theorem union_ad (H : Q.System A) : R0.AlmostDisjoint (⋃ i, A i) := by
  refine ⟨(H.ad 0).1.mono (subset_iUnion A 0),?_,?_⟩
  · intro x hx
    obtain ⟨k,h⟩ := mem_iUnion.mp hx
    exact (H.ad k).2.1 x h
  · intro x hx y hy ne
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    obtain ⟨l,hl⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy k l with h | h | h
    · exact H.overlap h hk hl
    · subst l
      exact (H.ad k).2.2 x hk y hl ne
    · rw [inter_comm]
      exact H.overlap h hl hk

theorem union_size (H : Q.System A) : #(⋃ i, A i) = boundingNumber := by
  refine le_antisymm ?_ ((H.size 0).ge.trans (mk_le_mk_of_subset (subset_iUnion A 0)))
  exact union_bound aleph0_lt_boundingNumber.le
    (mk_nat.le.trans aleph0_lt_boundingNumber.le) A fun i => (H.size i).le

/-- A point of an AD extension can be in at most one local family.
This removes one index, not a possibly large collection of rows. -/
theorem eventually_external (H : Q.System A) (a : Set ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, a ∉ A j := by
  by_cases h : ∃ i, a ∈ A i
  · obtain ⟨i,hi⟩ := h
    refine ⟨i+1,fun j hj e => ?_⟩
    have he := H.overlap (Nat.lt_of_succ_le hj) hi e
    rw [inter_self] at he
    exact (H.ad i).2.1 a hi he
  exact ⟨0,fun j _ e => h ⟨j,e⟩⟩

theorem miss_below (H : Q.System A) {D : Set (Set ℕ)}
    (h : (⋃ i, A i) ⊆ D) (hd : ADFamily D) (ha : a ∈ D) (p : Poset ℕ) :
    ∃ i k : ℕ, Q.q i ≤ p ∧ Disjoint (Q.successors i k) a := by
  obtain ⟨N,hN⟩ := H.eventually_external a
  obtain ⟨i,hi,hp⟩ := Q.dense p N
  have ho : a ∈ Orthogonal (A i) := fun b hb =>
    hd.2 a ha b (h (mem_iUnion.mpr ⟨i,hb⟩)) (fun e => hN i hi (e.symm ▸ hb))
  obtain ⟨k,hk⟩ := H.miss i a ho
  exact ⟨i,k,hp,hk⟩

end System

/-- A fixed, total Boolean name. Its i-th Boolean coefficient is the
regularized principal cone, with no auxiliary generic in the hypotheses. -/
noncomputable def name (i : ℕ) : Completion (Poset ℕ) := cone (Q.q i)

theorem infinite_name : InfiniteName Q.name := by
  intro N
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  apply cone_le_iSup_iff.mpr
  intro q _
  obtain ⟨i,hi,hq⟩ := Q.dense q N
  exact ⟨Q.q i,hq,i,le_iSup_of_le hi le_rfl⟩

/-- Compatibility with a chosen child forces every *later* sampled node
to be in the appropriate row. Prefixes stop being an issue at i+1. -/
theorem enters {p : Poset ℕ} {i k j : ℕ} (hp : p ≤ Q.q i)
    (he : (i,k) ∈ Cohen.graph p) (hij : i < j) (h : Compatible p (Q.q j)) :
    j ∈ Q.successors i k := by
  obtain ⟨r,hr,hj⟩ := h
  have copy (l m : ℕ) (hl : l < j) (hm : (l,m) ∈ Cohen.graph p) :
      (l,m) ∈ Cohen.graph (Q.q j) := by
    obtain ⟨a,ha⟩ := mem_support.mp ((Q.dom j l).mpr hl)
    have e := assigns r l m a (stronger.mp hr hm) (stronger.mp hj ha)
    exact e.symm ▸ ha
  refine ⟨stronger.mpr ?_,copy _ _ hij he⟩
  rintro ⟨l,m⟩ e
  have hl := (Q.dom i l).mp (mem_support.mpr ⟨m,e⟩)
  exact copy _ _ (hl.trans hij) (stronger.mp hp e)

theorem finite_name {a : Set ℕ}
    (h : ∀ p : Poset ℕ, ∃ i k : ℕ, Q.q i ≤ p ∧ Disjoint (Q.successors i k) a) :
    finiteOn Q.name a = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  unfold finiteOn
  apply cone_le_iSup_iff.mpr
  intro q _
  obtain ⟨i,k,hi,hk⟩ := h q
  obtain ⟨r,hr,he⟩ := add (show i ∉ support (Q.q i) by simp only [Q.dom,lt_self_iff_false,not_false_eq_true]) k
  refine ⟨r,hr.trans hi,i+1,le_iInf fun j => le_iInf fun hj => le_iInf fun e => ?_⟩
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra hn
  exact Set.disjoint_left.mp hk (Q.enters hr he hj (cone_compat.mp hn)) e

end Spanning
end CohenGrid

/-- One infinite name simultaneously witnesses destruction for every
ground AD extension, even before requiring that the extensions be maximal. -/
theorem cohen_obstruction :
    ∃ A : Set (Set ℕ), R0.AlmostDisjoint A ∧ #A = boundingNumber ∧
      ∃ v : ℕ → Completion (Cohen.Poset ℕ), InfiniteName v ∧
        ∀ D : Set (Set ℕ), A ⊆ D → ADFamily D → ∀ a ∈ D, finiteOn v a = ⊤ := by
  obtain ⟨Q⟩ := CohenGrid.exists_spanning
  obtain ⟨A,H⟩ := Q.exists_system
  exact ⟨⋃ i, A i,H.union_ad,H.union_size,Q.name,Q.infinite_name,
    fun _ h hd _ ha => Q.finite_name (H.miss_below h hd ha)⟩

/-- The same preservation criterion used by the Cohen forcing library:
no nonzero Boolean condition can force a new infinite subset to be
almost disjoint from every ground member. -/
def CohenIndestructible (A : Set (Set ℕ)) : Prop :=
  MAD A ∧ ∀ v : ℕ → Completion (Cohen.Poset ℕ), InfiniteName v →
    (⨅ a : A, finiteOn v a.val) = ⊥

theorem tight_cohen_indestructible {D : Set (Set ℕ)} (h : Tight D) :
    CohenIndestructible D :=
  ⟨h.weaklyTight.mad,fun _ hv => Cohen.preserves_mad h hv⟩

/-- Local forcing interpretation. Off p, fill the name with all natural
numbers before applying the global-name criterion. The old finite bounds
can vary below p, hence the Boolean join over cutoffs must be retained. -/
theorem cohen_indestructible_iff_local {A : Set (Set ℕ)} :
    CohenIndestructible A ↔ MAD A ∧
      ∀ (p : Completion (Cohen.Poset ℕ)) (v : ℕ → Completion (Cohen.Poset ℕ)),
        p ≤ infiniteValue v → (∀ a ∈ A, p ≤ finiteOn v a) → p = ⊥ := by
  constructor
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun p v hi hf => ?_⟩
    let w := fun n => v n ⊔ pᶜ
    have hw : InfiniteName w := by
      intro k
      apply top_unique
      refine (sup_compl_eq_top (x := p)).ge.trans (sup_le ?_ ?_)
      · exact (hi.trans (iInf_le _ k)).trans (iSup_le fun n =>
          iSup_le fun hn => le_iSup_of_le n (le_iSup_of_le hn le_sup_left))
      exact le_iSup_of_le k (le_iSup_of_le le_rfl le_sup_right)
    apply bot_unique
    apply le_trans _ (h w hw).le
    refine le_iInf fun a => ?_
    have l := hf a.val a.property
    rw [← inf_eq_left.mpr l]
    unfold finiteOn
    rw [inf_iSup_eq]
    refine iSup_le fun k => le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun e => ?_)
    change _ ≤ (v n ⊔ pᶜ)ᶜ
    rw [compl_sup,compl_compl]
    exact le_inf (inf_le_right.trans (iInf_le_of_le n (iInf_le_of_le hn (iInf_le _ e)))) inf_le_left
  · rintro ⟨ha,h⟩
    refine ⟨ha,fun v hv => h _ v (le_top.trans (infiniteValue_iff.mpr hv).ge) ?_⟩
    exact fun a e => iInf_le _ (⟨a,e⟩ : A)

/-- Theorem 3.2. The left side extends every small infinite AD seed; it
does not follow from existence of one Cohen-indestructible MAD family. -/
theorem cohen_indestructible_generic_iff :
    (∀ A : Set (Set ℕ), R0.AlmostDisjoint A → #A < 𝔠 →
      ∃ D, A ⊆ D ∧ CohenIndestructible D) ↔ boundingNumber = 𝔠 := by
  constructor
  · intro h
    apply le_antisymm (bounding_le_dominating.trans dominating_le_continuum)
    apply le_of_not_gt
    intro hl
    obtain ⟨A,ha,hb,v,hv,ho⟩ := cohen_obstruction
    obtain ⟨D,he,hd,hp⟩ := h A ha (hb.trans_lt hl)
    have hh : (⨅ a : D, finiteOn v a.val) = ⊤ :=
      top_unique (le_iInf fun a => (ho D he hd.1.2 a.val a.property).ge)
    exact top_ne_bot (hh.symm.trans (hp v hv))
  · intro h A ha hs
    obtain ⟨D,he,hd⟩ := tight_generic_iff.mpr h A ha hs
    exact ⟨D,he,tight_cohen_indestructible hd⟩

end InfinitaryCombinatorics.MADTheory

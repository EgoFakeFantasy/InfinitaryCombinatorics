import InfinitaryCombinatorics.MAD.EDStrong
import Mathlib.SetTheory.Descriptive.Tree

/-!
# Dense tree diagonalization and strongly MAD families of functions

Fischer–Switzer, *Tight eventually different families*, Definitions 2.1–2.2,
Proposition 2.3 and the extension conclusion of Theorem 2.4. We obtain the
extension under 𝔟 = 𝔠, using Raghavan's construction. The bridge is proved here:
for each positive cone, choose an escaping partial graph; no single branch
in the cone is required to be positive. All cones use one old witness.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants Descriptive

variable {F : Set (ℕ → ℕ)}

namespace EDTrees
variable {X : Set (ℕ × ℕ)} {T : tree ℕ} {t : List ℕ}

/-- Infinitely many *coordinates* allow a choice outside each finite
union. Infinitely many alternatives at one coordinate would not suffice. -/
def TailEscapes (F : Set (ℕ → ℕ)) (X : Set (ℕ × ℕ)) :=
  ∀ H : Finset (ℕ → ℕ), (∀ g ∈ H, g ∈ F) → ∀ N : ℕ,
    ∃ n ≥ N, ∃ m, (n,m) ∈ X ∧ ∀ g ∈ H, m ≠ g n

/-- Adding the columns is *exactly* the extra requirement of having
arbitrarily late pairs. This is different from merely avoiding graphs. -/
theorem tailEscapes_iff :
    TailEscapes F X ↔ ¬ InIdeal (withColumns F) X := by
  classical
  constructor
  · rintro out ⟨S, fin, sub, cover⟩
    let G := F ∩ (graph ⁻¹' S)
    have fg : G.Finite := (fin.preimage graph_injective.injOn).subset inter_subset_right
    have exc := (fin.preimage column_injective.injOn).union
      ((show (X \ ⋃ a ∈ S, a).Finite from cover).image Prod.fst)
    obtain ⟨k, hk⟩ := exc.bddAbove
    obtain ⟨n, large, m, mem, miss⟩ := out fg.toFinset (fun _ h => (fg.mem_toFinset.mp h).1) (k+1)
    have late : ¬ n ≤ k := Nat.not_le.mpr large
    by_cases inside : (n, m) ∈ ⋃ a ∈ S, a
    · obtain ⟨a, ha, hm⟩ := mem_iUnion₂.mp inside
      rcases sub ha with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
      · exact miss g (fg.mem_toFinset.mpr ⟨hg, ha⟩) hm
      · have eq : n = i := hm
        subst i
        exact late (hk (Or.inl ha))
    · exact late (hk (Or.inr ⟨(n,m), ⟨mem, inside⟩, rfl⟩))
  · intro pos H sub N
    let S := graph '' (H : Set (ℕ → ℕ)) ∪ column '' {i : ℕ | i < N}
    have fin : S.Finite := (H.finite_toSet.image _).union ((finite_lt_nat N).image _)
    have sm : S ⊆ withColumns F := union_subset_union (image_mono (fun _ h => sub _ h))
      (image_subset_range _ _)
    have out : ¬ X ⊆ ⋃ a ∈ S, a :=
      fun h => pos ⟨S, fin, sm, almostSubset_of_subset h⟩
    obtain ⟨⟨n,m⟩, mem, notin⟩ := Set.not_subset.mp out
    refine ⟨n, le_of_not_gt fun lt => notin (mem_iUnion₂.mpr
      ⟨column n, Or.inr (mem_image_of_mem _ lt), rfl⟩), m, mem, ?_⟩
    exact fun g hg eq => notin (mem_iUnion₂.mpr
      ⟨graph g, Or.inl (mem_image_of_mem _ hg), eq⟩)

theorem TailEscapes.active (out : TailEscapes F X) (vd : VanDouwen F) :
    {g ∈ F | (X ∩ graph g).Infinite}.Infinite := by
  classical
  intro fin
  let H := fin.toFinset
  let s := {n | ∃ m, (n,m) ∈ X ∧ ∀ g ∈ H, m ≠ g n}
  have inf : s.Infinite := by
    apply infinite_of_forall_exists_gt
    intro N
    obtain ⟨n, le, h⟩ := out H (fun _ hm => (fin.mem_toFinset.mp hm).1) (N+1)
    exact ⟨n, h, le⟩
  have pick : ∀ n ∈ s, ∃ m, (n,m) ∈ X ∧ ∀ g ∈ H, m ≠ g n := fun _ hn => hn
  choose! f hf miss using pick
  obtain ⟨g, hg, hit⟩ := vd.2 s inf f
  have active : g ∈ H := by
    apply fin.mem_toFinset.mpr
    refine ⟨hg, fun small => hit ((small.image Prod.fst).subset ?_)⟩
    rintro n ⟨hn, eq⟩
    exact ⟨(n,f n), ⟨hf n hn, eq⟩, rfl⟩
  obtain ⟨n, hn, eq⟩ := hit.nonempty
  exact miss n hn g active eq

theorem TailEscapes.partial_selector (out : TailEscapes F X) (vd : VanDouwen F) :
    ∃ s f, AvoidsGraphs F (partialGraph s f) ∧ partialGraph s f ⊆ X := by
  obtain ⟨f, pos, k, hk, sub⟩ := avoid_total_of_active vd.1 (out.active vd)
  let s := {n | (n, f n) ∈ X}
  refine ⟨s, f, ?_, ?_⟩
  · intro small
    apply pos
    apply (small.union (inIdeal_of_mem (mem_image_of_mem graph hk))).mono
    rintro ⟨n, m⟩ (eq : m = f n)
    subst m
    exact (sub (show (n, f n) ∈ graph f from rfl)).imp_left (fun h => ⟨h, rfl⟩)
  · rintro ⟨n, m⟩ ⟨h, (eq : m = f n)⟩
    subst m
    exact h

end EDTrees

/-- One graph simultaneously meets a countable collection of relations
at arbitrarily large first coordinates. The relations need not be graphs. -/
theorem StronglyMADED.relations (h : StronglyMADED F) {ι : Type} [Countable ι]
    (X : ι → Set (ℕ × ℕ)) (out : ∀ i, EDTrees.TailEscapes F (X i)) :
    ∃ g ∈ F, ∀ i N, ∃ n ≥ N, (n, g n) ∈ X i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl he =>
    obtain ⟨g, mem⟩ := (maximalED_infinite h.1).nonempty
    exact ⟨g, mem, fun i => isEmptyElim i⟩
  | inr hn =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    choose s f pos sub using fun n => (out (e n)).partial_selector h.vanDouwen
    obtain ⟨g, mem, hit⟩ := h.partial s f pos
    refine ⟨g, mem, fun i N => ?_⟩
    obtain ⟨j, rfl⟩ := he i
    obtain ⟨n, ⟨hn, eq⟩, gt⟩ := (hit j).exists_gt N
    exact ⟨n, gt.le, sub j ⟨hn, eq.symm⟩⟩

namespace EDTrees
variable {T : tree ℕ} {t : List ℕ}

/-- Pruned trees as in Fischer–Switzer. -/
def Pruned (T : tree ℕ) :=
  ∀ t ∈ T, ∃ s ∈ T, t <+: s ∧ t.length < s.length

/-- Union of the graphs in the cone of t. Shorter prefixes add no pairs
since the graph of t already includes each of their graphs. -/
def edges (T : tree ℕ) (t : List ℕ) :=
  {p : ℕ × ℕ | ∃ s ∈ T, t <+: s ∧ ∃ h : p.1 < s.length, s[p.1] = p.2}

/-- Definition 2.1. Not the positive sets of an assumed ideal of trees. -/
def Positive (F : Set (ℕ → ℕ)) (T : tree ℕ) :=
  Pruned T ∧ ∀ t ∈ T, AvoidsGraphs F (edges T t)

/-- Dense diagonalization requires a *new* coordinate above every node. -/
def Diagonalizes (g : ℕ → ℕ) (T : tree ℕ) :=
  ∀ t ∈ T, ∃ s ∈ T, t <+: s ∧ ∃ n ≥ t.length, ∃ h : n < s.length, s[n] = g n

theorem Pruned.longer (h : Pruned T) (ht : t ∈ T) (N : ℕ) :
    ∃ s ∈ T, t <+: s ∧ N ≤ s.length := by
  induction N with
  | zero => exact ⟨t, ht, by simp, Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨u, hu, pre, le⟩ := ih
    obtain ⟨v, hv, ext, lt⟩ := h u hu
    exact ⟨v, hv, pre.trans ext, Nat.succ_le_of_lt (le.trans_lt lt)⟩

/-- Move down the tree *before* choosing an edge. The finitely many
coordinates of the new stem then contribute only finitely many pairs. -/
theorem Positive.escapes (h : Positive F T) (ht : t ∈ T) :
    TailEscapes F (edges T t) := by
  intro H sub N
  obtain ⟨u, hu, ext, len⟩ := h.1.longer ht N
  let G := graph '' (H : Set (ℕ → ℕ))
  have hi := avoid_graphs_iff.mp (h.2 _ hu) G (H.finite_toSet.image _)
    (image_mono (show (H : Set (ℕ → ℕ)) ⊆ F from fun _ m => sub _ m))
  let stemEdges := fun i : Fin u.length => (i.val, u[i.val])
  obtain ⟨⟨n,m⟩, ⟨⟨s, hs, pre, hns, eq⟩, miss⟩, later⟩ :=
    (hi.diff (finite_range stemEdges)).nonempty
  have le : u.length ≤ n := by
    by_contra! lt
    exact later ⟨⟨n,lt⟩, Prod.ext rfl ((pre.getElem lt).trans eq)⟩
  refine ⟨n, len.trans le, m, ⟨s, hs, ext.trans pre, hns, eq⟩, ?_⟩
  exact fun g hg he => miss (mem_iUnion₂.mpr ⟨graph g, mem_image_of_mem _ hg, he⟩)

theorem positive_iff :
    Positive F T ↔ Pruned T ∧ ∀ t ∈ T, ¬ InIdeal (withColumns F) (edges T t) := by
  refine ⟨fun h => ⟨h.1, fun _ ht => tailEscapes_iff.mp (h.escapes ht)⟩,
    fun h => ⟨h.1, fun t ht sm => h.2 _ ht ?_⟩⟩
  obtain ⟨S, fin, sub, cov⟩ := sm
  exact ⟨S, fin, sub.trans subset_union_left, cov⟩

/-- The tree of initial segments of a single real. -/
def line (f : ℕ → ℕ) : tree ℕ where
  val := {t | ∀ (n : ℕ) (hn : n < t.length), t[n] = f n}
  property := by
    intro t a ht i hi
    exact ((List.prefix_append t [a]).getElem hi).trans (ht i _)

private def seg (f : ℕ → ℕ) (n : ℕ) := List.ofFn (fun i : Fin n => f i.val)

private theorem seg_ok (f : ℕ → ℕ) (n : ℕ) :
    seg f n ∈ line f ∧ (seg f n).length = n :=
  ⟨fun _ h => List.getElem_ofFn h, List.length_ofFn⟩

private theorem seg_ext {f : ℕ → ℕ} (ht : t ∈ line f) {n : ℕ} (hn : t.length ≤ n) :
    t <+: seg f n := by
  refine List.prefix_iff_getElem.mpr ⟨hn.trans_eq (seg_ok f n).2.symm, fun i hi => ?_⟩
  exact (ht i hi).trans ((seg_ok f n).1 i _).symm

theorem edges_line {f : ℕ → ℕ} (ht : t ∈ line f) : edges (line f) t = graph f := by
  ext ⟨n,m⟩
  constructor
  · rintro ⟨s, hs, _, hn, eq⟩
    exact eq.symm.trans (hs _ hn)
  · intro h
    let k := t.length + n + 1
    have lt : n < (seg f k).length := by rw [(seg_ok f k).2]; omega
    exact ⟨_, (seg_ok f k).1, seg_ext ht (by omega : t.length ≤ k), lt,
      ((seg_ok f k).1 n lt).trans (show m = f n from h).symm⟩

theorem line_positive {f : ℕ → ℕ} (pos : AvoidsGraphs F (graph f)) :
    Positive F (line f) := by
  constructor
  · intro t ht
    obtain ⟨mem, eq⟩ := seg_ok f (t.length + 1)
    exact ⟨_, mem, seg_ext ht (by omega), by omega⟩
  · intro t ht
    rw [edges_line ht]
    exact pos

theorem diagonalizes_line {f g : ℕ → ℕ} (h : Diagonalizes g (line f)) :
    {n | f n = g n}.Infinite := by
  apply infinite_of_forall_exists_gt
  intro N
  obtain ⟨mem, eq⟩ := seg_ok f (N+1)
  obtain ⟨s, hs, _, n, large, hn, hit⟩ := h _ mem
  exact ⟨n, (hs _ hn).symm.trans hit, by omega⟩

end EDTrees

/-- Fischer–Switzer Definition 2.2. -/
def TightED (F : Set (ℕ → ℕ)) :=
  F.Pairwise ED ∧ ∀ T : ℕ → tree ℕ, (∀ i, EDTrees.Positive F (T i)) →
    ∃ g ∈ F, ∀ i, EDTrees.Diagonalizes g (T i)

theorem TightED.stronglyMADED (h : TightED F) : StronglyMADED F := by
  refine stronglyMADED_of_hits h.1 (fun u pos => ?_)
  obtain ⟨g, hg, diag⟩ := h.2 (fun i => EDTrees.line (u i))
    (fun i => EDTrees.line_positive (pos i))
  exact ⟨g, hg, fun i => EDTrees.diagonalizes_line (diag i)⟩

theorem StronglyMADED.tightED (h : StronglyMADED F) : TightED F := by
  refine ⟨h.1.1, fun T ht => ?_⟩
  let I := {p : ℕ × List ℕ // p.2 ∈ T p.1}
  obtain ⟨g, hg, all⟩ := h.relations (fun p : I => EDTrees.edges (T p.val.1) p.val.2)
    (fun p => (ht _).escapes p.property)
  refine ⟨g, hg, fun i t mem => ?_⟩
  obtain ⟨n, le, s, hs, ext, hn, hit⟩ := all ⟨(i,t), mem⟩ t.length
  exact ⟨s, hs, ext, n, le, hn, hit⟩

theorem tightED_iff_stronglyMADED : TightED F ↔ StronglyMADED F :=
  ⟨TightED.stronglyMADED, StronglyMADED.tightED⟩

/-- Fischer–Switzer Proposition 2.3. -/
theorem TightED.maximal (h : TightED F) : MaximalED F := h.stronglyMADED.1

theorem tightED_extension (h : boundingNumber = 𝔠)
    (ad : F.Pairwise ED) (hc : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ TightED D := by
  obtain ⟨D, sub, card, strong⟩ := stronglyMADED_extension h ad hc
  exact ⟨D, sub, card, strong.tightED⟩

/-- A countable positive-relation test with the *same single graph*.
The converse uses just total graphs; no category or forcing hypothesis. -/
theorem stronglyMADED_iff_relations : StronglyMADED F ↔ F.Pairwise ED ∧
    ∀ X : ℕ → Set (ℕ × ℕ), (∀ i, ¬ InIdeal (withColumns F) (X i)) →
      ∃ g ∈ F, ∀ i, {n | (n, g n) ∈ X i}.Infinite := by
  constructor
  · intro h
    refine ⟨h.1.1, fun X pos => ?_⟩
    obtain ⟨g, hg, hit⟩ := h.relations X (fun i => EDTrees.tailEscapes_iff.mpr (pos i))
    refine ⟨g, hg, fun i => infinite_of_forall_exists_gt (fun k => ?_)⟩
    obtain ⟨n, le, hn⟩ := hit i (k+1)
    exact ⟨n, hn, le⟩
  · rintro ⟨ad, test⟩
    refine stronglyMADED_of_hits ad (fun u pos => ?_)
    have good (i : ℕ) : ¬ InIdeal (withColumns F) (graph (u i)) := by
      have mem : [] ∈ EDTrees.line (u i) := fun _ hn => (Nat.not_lt_zero _ hn).elim
      rw [← EDTrees.edges_line mem]
      exact (EDTrees.positive_iff.mp (EDTrees.line_positive (pos i))).2 _ mem
    obtain ⟨g, hg, hit⟩ := test (fun i => graph (u i)) good
    exact ⟨g, hg, fun i => (hit i).mono
      (fun n hn => (show g n = u i n from hn).symm)⟩

/-- In the graph-plus-columns encoding, one graph already witnesses
ordinary set-ideal tightness. We do not assert the converse. -/
theorem StronglyMADED.tight_graphs (h : StronglyMADED F) : Tight (withColumns F) := by
  refine ⟨withColumns_ad h.1.1, fun X pos => ?_⟩
  obtain ⟨g, hg, hit⟩ := (stronglyMADED_iff_relations.mp h).2 X pos
  have m : graph g ∈ withColumns F := Or.inl (mem_image_of_mem _ hg)
  refine ⟨_, inIdeal_of_mem m, fun i small => hit i ((small.image Prod.fst).subset ?_)⟩
  exact fun n hn => ⟨(n,g n), ⟨hn, rfl⟩, rfl⟩

end InfinitaryCombinatorics.MADTheory

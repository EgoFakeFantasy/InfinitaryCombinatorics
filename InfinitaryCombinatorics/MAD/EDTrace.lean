import InfinitaryCombinatorics.MAD.Graphs
import InfinitaryCombinatorics.MAD.Ideal
import InfinitaryCombinatorics.Invariants.Slaloms

/-! Raghavan, *There is a Van Douwen MAD family*, Definitions 5–9,
Lemmas 5 and 6. Partial functions are restrictions of total functions to
a set of inputs. No vertical lines are added to the ideal of graphs.
Local maximality permits finite trace families (Convention 3). -/
namespace InfinitaryCombinatorics.MADTheory
open Set Invariants

variable {F : Set (ℕ → ℕ)} {s : Set ℕ} {f g : ℕ → ℕ} {X : Set (ℕ × ℕ)}

/-- A set of pairs is not covered, even up to finite error, by
finitely many graphs in the family. -/
def AvoidsGraphs (F : Set (ℕ → ℕ)) (X : Set (ℕ × ℕ)) :=
  ¬ InIdeal (graph '' F) X

def partialGraph (s : Set ℕ) (f : ℕ → ℕ) := {p : ℕ × ℕ | p.1 ∈ s ∧ p.2 = f p.1}

def graphSlices (F : Set (ℕ → ℕ)) (f : ℕ → ℕ) :=
  {a : Set (ℕ × ℕ) | a.Infinite ∧ ∃ g ∈ F, graph f ∩ graph g = a}

def edTrace (F : Set (ℕ → ℕ)) := {f | MaximalOn (graphSlices F f) (graph f)}

def TrivialEDTrace (F : Set (ℕ → ℕ)) :=
  ∀ f ∈ edTrace F, ¬ AvoidsGraphs F (graph f)

/-- Steprāns's notion for functions, not tightness of a set ideal. -/
def StronglyMADED (F : Set (ℕ → ℕ)) :=
  MaximalED F ∧ ∀ u : ℕ → ℕ → ℕ, (∀ i, AvoidsGraphs F (graph (u i))) →
    ∃ g ∈ F, ∀ i, {n | u i n = g n}.Infinite

theorem graph_ad (h : F.Pairwise ED) : ADFamily (graph '' F) :=
  ADFamily.mono (withColumns_ad h).2 subset_union_left

theorem avoid_graphs_iff :
    AvoidsGraphs F X ↔ ∀ H : Set (Set (ℕ × ℕ)), H.Finite → H ⊆ graph '' F →
      (X \ ⋃ a ∈ H, a).Infinite := by
  constructor
  · exact fun h H hf hs small => h ⟨H,hf,hs,small⟩
  rintro h ⟨H,hf,hs,small⟩
  exact h H hf hs small

theorem partialGraph_infinite : (partialGraph s f).Infinite ↔ s.Infinite := by
  have eq : partialGraph s f = (fun n => (n,f n)) '' s := by
    ext ⟨n,m⟩
    exact ⟨fun h => ⟨n,h.1,Prod.ext rfl h.2.symm⟩,by rintro ⟨i,h,e⟩; exact e ▸ (show (i,f i) ∈ partialGraph s f from ⟨h,rfl⟩)⟩
  rw [eq]
  exact ⟨fun h k => h (k.image _),fun h => h.image (fun _ _ _ _ e => (Prod.mk.inj e).1)⟩

theorem graphSlices_ad (h : F.Pairwise ED) (f : ℕ → ℕ) :
    ADFamily (graphSlices F f) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro _ ⟨_,g,hg,rfl⟩ _ ⟨_,k,hk,rfl⟩ ne
  have dif : graph g ≠ graph k := fun he => ne (he ▸ rfl)
  exact ((graph_ad h).2 _ (mem_image_of_mem _ hg) _ (mem_image_of_mem _ hk) dif).subset
    (fun _ hx => ⟨hx.1.2,hx.2.2⟩)

/-- A total function is in the trace iff every infinite part of its
graph has an infinite intersection with a member. -/
theorem mem_edTrace_iff (h : F.Pairwise ED) :
    f ∈ edTrace F ↔ ∀ Y ⊆ graph f, Y.Infinite → ∃ g ∈ F, (Y ∩ graph g).Infinite := by
  constructor
  · intro hm Y hy hi
    obtain ⟨_,⟨_,g,hg,rfl⟩,hh⟩ := hm.2.2 Y hy hi
    refine ⟨g,hg,?_⟩
    apply hh.mono
    exact fun _ hz => ⟨hz.1,hz.2.2⟩
  intro he
  refine ⟨graphSlices_ad h f,?_,?_⟩
  · rintro _ ⟨_,g,_,rfl⟩
    exact inter_subset_left
  intro Y hy hi
  obtain ⟨g,hg,hh⟩ := he Y hy hi
  refine ⟨graph f ∩ graph g,⟨?_,g,hg,rfl⟩,?_⟩
  · apply hh.mono
    exact fun _ z => ⟨hy z.1,z.2⟩
  · apply hh.mono
    exact fun _ hz => ⟨hz.1,hy hz.1,hz.2⟩

theorem mem_edTrace_iff_agreement (h : F.Pairwise ED) :
    f ∈ edTrace F ↔ ∀ s : Set ℕ, s.Infinite → ∃ g ∈ F, {n ∈ s | f n = g n}.Infinite := by
  rw [mem_edTrace_iff h]
  constructor
  · intro hit s hs
    obtain ⟨g,hg,hi⟩ := hit (partialGraph s f) (fun _ e => e.2) (partialGraph_infinite.mpr hs)
    refine ⟨g,hg,fun hf => hi ((hf.image (fun n => (n,f n))).subset ?_)⟩
    exact fun p hp => ⟨p.1,⟨hp.1.1,hp.1.2.symm.trans hp.2⟩,Prod.ext rfl hp.1.2.symm⟩
  intro hit Y hy hi
  let t := {n | (n,f n) ∈ Y}
  have it : t.Infinite := by
    intro small
    apply hi
    apply (small.image (fun n => (n,f n))).subset
    rintro ⟨n,m⟩ hm
    have eq : m = f n := hy hm
    subst m
    exact ⟨n,hm,rfl⟩
  obtain ⟨g,hg,hh⟩ := hit t it
  exact ⟨g,hg,fun small => hh ((small.image Prod.fst).subset
    fun n hn => ⟨(n,f n),⟨hn.1,hn.2⟩,rfl⟩)⟩

/-- The transfer in Lemma 5 uses only the hitting condition, not the
size or the almost disjointness of the test family. -/
theorem vanDouwen_of_trace_hits (h : F.Pairwise ED) {T : Set (ℕ → ℕ)}
    (sub : T ⊆ edTrace F)
    (hit : ∀ s : Set ℕ, s.Infinite → ∀ f : ℕ → ℕ, ∃ g ∈ T, {n ∈ s | f n = g n}.Infinite) :
    VanDouwen F := by
  refine ⟨h,fun s hs f => ?_⟩
  obtain ⟨g,hg,hi⟩ := hit s hs f
  obtain ⟨k,hk,he⟩ := (mem_edTrace_iff_agreement h).mp (sub hg) _ hi
  refine ⟨k,hk,?_⟩
  apply he.mono
  exact fun _ hz => ⟨hz.1.1,hz.1.2.trans hz.2⟩

theorem vanDouwen_iff_full_trace (h : F.Pairwise ED) :
    VanDouwen F ↔ edTrace F = univ := by
  constructor
  · intro hv
    exact eq_univ_of_forall fun f => (mem_edTrace_iff_agreement h).mpr fun s hs => hv.2 s hs f
  intro he
  exact ⟨h,fun s hs f => (mem_edTrace_iff_agreement h).mp (he.symm ▸ mem_univ f) s hs⟩

theorem maximalED_infinite (h : MaximalED F) : F.Infinite := by
  intro fin
  choose f hf using fun n : ℕ => (fin.image (fun g => g n)).exists_notMem
  obtain ⟨g,hg,he⟩ := h.2 f
  exact he (finite_empty.subset fun n hn => (hf n ⟨g,hg,hn.symm⟩).elim)

/-- Lemma 6. Use two distinct fillers for the complements of the
domains. An old graph cannot have infinite agreement with both. -/
theorem StronglyMADED.partial (h : StronglyMADED F) (s : ℕ → Set ℕ) (u : ℕ → ℕ → ℕ)
    (hu : ∀ i, AvoidsGraphs F (partialGraph (s i) (u i))) :
    ∃ g ∈ F, ∀ i, {n ∈ s i | u i n = g n}.Infinite := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := (maximalED_infinite h.1).nontrivial
  let fill (i : ℕ) (k : ℕ → ℕ) (n : ℕ) := if n ∈ s i then u i n else k n
  let v (n : ℕ) := fill (Nat.unpair n).1 (if (Nat.unpair n).2 = 0 then a else b)
  have good (n : ℕ) : AvoidsGraphs F (graph (v n)) := by
    intro small
    apply hu (Nat.unpair n).1
    apply small.mono
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact hy.trans (by simp [v,fill,hx])
  obtain ⟨g,hg,hi⟩ := h.2 v good
  refine ⟨g,hg,fun i small => ?_⟩
  have eq (k : ℕ → ℕ) (hk : k ∈ F) (hit : {n | fill i k n = g n}.Infinite) : k = g := by
    by_contra dif
    apply hit
    apply (small.union (h.1.1 hk hg dif)).subset
    intro n hn
    by_cases m : n ∈ s i
    · exact Or.inl ⟨m,by simpa [fill,m] using hn⟩
    exact Or.inr (by simpa [fill,m] using hn)
  have ea : a = g := eq a ha (by simpa [v] using hi (Nat.pair i 0))
  have eb : b = g := eq b hb (by simpa [v] using hi (Nat.pair i 1))
  exact ne (ea.trans eb.symm)

theorem StronglyMADED.vanDouwen (h : StronglyMADED F) : VanDouwen F := by
  refine ⟨h.1.1,fun s hs f => ?_⟩
  by_cases pos : AvoidsGraphs F (partialGraph s f)
  · obtain ⟨g,hg,hi⟩ := h.partial (fun _ => s) (fun _ => f) (fun _ => pos)
    exact ⟨g,hg,hi 0⟩
  have small : InIdeal (graph '' F) (partialGraph s f) := not_not.mp pos
  by_contra bad
  apply (partialGraph_infinite (f := f)).mpr hs
  suffices partialGraph s f ∈ Orthogonal (graph '' F) by
    simpa using orthogonal_generated_iff.mpr this (partialGraph s f) small
  rintro _ ⟨g,hg,rfl⟩
  have fin : {n ∈ s | f n = g n}.Finite := not_infinite.mp fun hi => bad ⟨g,hg,hi⟩
  exact (fin.image (fun n => (n,f n))).subset
    fun p hp => ⟨p.1,⟨hp.1.1,hp.1.2.symm.trans hp.2⟩,Prod.ext rfl hp.1.2.symm⟩

end InfinitaryCombinatorics.MADTheory

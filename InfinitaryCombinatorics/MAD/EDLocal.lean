import InfinitaryCombinatorics.MAD.EDTrace

/-! Raghavan's Lemma 7 in both directions. In fact it suffices
that the family is eventually different: maximality is not required.
An infinite collection of active graphs is diagonalized on distinct
input coordinates before passing to the trace of a total function. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Invariants

variable {F : Set (ℕ → ℕ)} {X : Set (ℕ × ℕ)}

/-- Choose disjoint infinite sets of inputs on countably many graphs
and splice them into a single total function. Off the chosen inputs
it uses the zeroth graph, so it adds no other uncontrolled pairs. -/
theorem splice_active_graphs (u : ℕ → ℕ → ℕ)
    (active : ∀ i, (X ∩ graph (u i)).Infinite) :
    ∃ f, graph f ⊆ X ∪ graph (u 0) ∧ ∀ i, (graph f ∩ graph (u i)).Infinite := by
  classical
  have pts (i : ℕ) : {n | (n,u i n) ∈ X}.Infinite := by
    intro small
    apply active i
    apply (small.image (fun n => (n,u i n))).subset
    rintro ⟨n,m⟩ ⟨hx,(he : m = u i n)⟩
    subst m
    exact ⟨n,hx,rfl⟩
  choose next sel high using fun i k => infinite_tail_point (pts i) k
  let d : ℕ → ℕ := Nat.rec (next 0 0) (fun n m => next (Nat.unpair (n+1)).1 (m+1))
  have inj : Function.Injective d :=
    (strictMono_nat_of_lt_succ (f := d) fun n => high _ _).injective
  let g (n : ℕ) := u (Nat.unpair n).1 (d n)
  have hit (n : ℕ) : (d n,g n) ∈ X := by
    cases n with
    | zero => exact sel 0 0
    | succ n => exact sel _ _
  let f := Function.extend d g (u 0)
  refine ⟨f,?_,fun i => ?_⟩
  · rintro ⟨n,m⟩ (hm : m = f n)
    subst m
    rcases Classical.em (n ∈ range d) with hn | hn
    · obtain ⟨k,rfl⟩ := hn
      exact Or.inl (by rw [show f (d k) = g k from inj.extend_apply _ _ _]; exact hit k)
    exact Or.inr (Function.extend_apply' (f := d) g (u 0) n hn)
  let p (j : ℕ) := (d (Nat.pair i j),g (Nat.pair i j))
  have pinj : Function.Injective p :=
    fun _ _ e => (Nat.pair_eq_pair.mp (inj (Prod.mk.inj e).1)).2
  apply (infinite_range_of_injective pinj).mono
  rintro _ ⟨j,rfl⟩
  exact ⟨(inj.extend_apply g (u 0) _).symm,by simp [graph,p,g]⟩

/-- Hitting infinitely many distinct old graphs infinitely often
prevents a finite graph cover, even modulo a finite error. -/
theorem avoid_of_infinite_graph_hits (h : F.Pairwise ED)
    (act : {g ∈ F | (X ∩ graph g).Infinite}.Infinite) : AvoidsGraphs F X := by
  rintro ⟨G,hG,sub,cov⟩
  apply act
  apply (hG.preimage graph_injective.injOn).subset
  intro g hg
  by_contra out
  have fin (b) (hb : b ∈ G) : (graph g ∩ b).Finite :=
    (graph_ad h).2 _ (mem_image_of_mem _ hg.1) b (sub hb)
      (fun e => out (show graph g ∈ G from e.symm ▸ hb))
  apply hg.2
  apply (cov.union (hG.biUnion fin)).subset
  intro z hz
  by_cases mem : z ∈ ⋃ a ∈ G, a
  · obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp mem
    exact Or.inr (mem_iUnion₂.mpr ⟨a,ha,hz.2,he⟩)
  exact Or.inl ⟨hz.1,mem⟩

theorem avoid_total_of_active (h : F.Pairwise ED)
    (act : {g ∈ F | (X ∩ graph g).Infinite}.Infinite) :
    ∃ f, AvoidsGraphs F (graph f) ∧ ∃ k ∈ F, graph f ⊆ X ∪ graph k := by
  let e := act.natEmbedding _
  let u (i) := (e i).val
  obtain ⟨f,sub,hit⟩ := splice_active_graphs (X := X) u (fun i => (e i).property.2)
  refine ⟨f,avoid_of_infinite_graph_hits h ?_,u 0,(e 0).property.1,sub⟩
  apply (infinite_range_of_injective (f := u) (Subtype.val_injective.comp e.injective)).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨(e i).property.1,hit i⟩

/-- Definition 8 and Lemma 7: triviality of the trace is exactly
local escape for the family of graphs, without vertical lines. -/
theorem trivial_trace_iff_graph_nowhereMAD (h : F.Pairwise ED) :
    TrivialEDTrace F ↔ NowhereMAD (graph '' F) := by
  constructor
  · intro tr
    refine ⟨graph_ad h,fun X pos => ?_⟩
    by_cases he : {g ∈ F | (X ∩ graph g).Infinite}.Finite
    · let H := graph '' {g ∈ F | (X ∩ graph g).Infinite}
      have inf := avoid_graphs_iff.mp (show AvoidsGraphs F X from pos)
        H (he.image _) (image_mono (fun _ m => m.1))
      refine ⟨X \ ⋃ a ∈ H, a,sdiff_subset,inf,?_⟩
      rintro _ ⟨g,hg,rfl⟩
      by_cases m : (X ∩ graph g).Infinite
      · have mem : graph g ∈ H := mem_image_of_mem _ ⟨hg,m⟩
        exact finite_empty.subset fun _ hz => (hz.1.2 (mem_iUnion₂.mpr ⟨_,mem,hz.2⟩)).elim
      exact (not_infinite.mp m).subset fun _ hz => ⟨hz.1.1,hz.2⟩
    obtain ⟨f,hf,k,hk,sub⟩ := avoid_total_of_active h he
    have no : f ∉ edTrace F := fun mem => tr f mem hf
    rw [mem_edTrace_iff h] at no
    push Not at no
    obtain ⟨Y,hy,hi,miss⟩ := no
    have small : (Y ∩ graph k).Finite := by simpa using miss k hk
    have ht : (Y \ graph k).Infinite :=
      by apply (hi.diff small).mono; exact fun _ hz => ⟨hz.1,fun m => hz.2 ⟨hz.1,m⟩⟩
    refine ⟨Y \ graph k,fun _ hz => (sub (hy hz.1)).resolve_right hz.2,ht,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact (show (Y ∩ graph g).Finite by simpa using miss g hg).subset
      fun _ z => ⟨z.1.1,z.2⟩
  intro hm f mem pos
  obtain ⟨Y,sub,inf,miss⟩ := hm.2 _ pos
  obtain ⟨g,hg,hit⟩ := (mem_edTrace_iff h).mp mem Y sub inf
  exact hit (miss _ (mem_image_of_mem _ hg))

theorem VanDouwen.nontrivial_trace (h : VanDouwen F) : ¬ TrivialEDTrace F := by
  have inf := maximalED_infinite (maximalED_of_vanDouwen h)
  have act : {g ∈ F | ((univ : Set (ℕ × ℕ)) ∩ graph g).Infinite}.Infinite :=
    inf.mono fun g hg => ⟨hg,by
      rw [univ_inter]
      exact (graph_ad h.1).1 _ (mem_image_of_mem _ hg)⟩
  obtain ⟨f,hf,_⟩ := avoid_total_of_active h.1 act
  have m : f ∈ edTrace F := by
    rw [(vanDouwen_iff_full_trace h.1).mp h]
    exact mem_univ _
  exact fun tr => tr f m hf

end InfinitaryCombinatorics.MADTheory

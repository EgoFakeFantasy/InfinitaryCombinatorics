import InfinitaryCombinatorics.MAD.Graphs
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Perfect-set input for analytic families of functions

Fischer–Switzer, *Tight eventually different families*, first step of
Theorem 3.3. We use all analytic subsets of Baire space, not only Borel
ones or images under injective parametrizations. A binary splitting
scheme in the parameter space separates **images**, not just parameters.
-/

namespace InfinitaryCombinatorics.MADTheory.EDCantor
open Set MeasureTheory TopologicalSpace

abbrev Seq := ℕ → ℕ

theorem inside {α : Type} [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (ℕ → α)} {x : ℕ → α} (ho : IsOpen s) (hx : x ∈ s) :
    ∃ n, PiNat.cylinder x n ⊆ s := by
  obtain ⟨_, ⟨y, n, rfl⟩, hy, sub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => α)).exists_subset_of_mem_open hx ho
  exact ⟨n, fun _ hz => sub (fun i hi => (hz i hi).trans (hy i hi))⟩

private structure Node (f : Seq → Seq) where
  pt : Seq
  depth : ℕ
  big : ¬ (f '' PiNat.cylinder pt depth).Countable

variable {f : Seq → Seq}

private def region (u : Node f) := PiNat.cylinder u.pt u.depth

/-- Each positive cylinder has two arbitrarily small refinements whose
images are uncountable and disjoint. -/
private theorem split (hf : Continuous f) (u : Node f) :
    ∃ v : Bool → Node f, (∀ b, region (v b) ⊆ region u ∧ u.depth < (v b).depth) ∧
      Disjoint (f '' region (v false)) (f '' region (v true)) := by
  classical
  let thin := {U : Set Seq | IsOpen U ∧ (f '' U).Countable}
  let G := ⋃ U : thin, U.val
  obtain ⟨D, hD, cover⟩ := eq_open_union_countable (fun U : thin => U.val)
    fun U => U.property.1
  have small : (f '' G).Countable := by
    apply (hD.biUnion (fun U _ => U.property.2)).mono
    rintro _ ⟨x, hx, rfl⟩
    rw [show G = ⋃ U ∈ D, U.val from cover.symm] at hx
    obtain ⟨U, hU, mem⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨U, hU, x, mem, rfl⟩
  have hi : (f '' (region u \ G)).Infinite := by
    intro fin
    apply u.big
    apply (small.union fin.countable).mono
    rintro _ ⟨x, hx, rfl⟩
    by_cases m : x ∈ G
    · exact Or.inl (mem_image_of_mem _ m)
    · exact Or.inr ⟨x, ⟨hx, m⟩, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, ne⟩ := hi.nontrivial
  obtain ⟨U, V, op, op', xU, yV, dis⟩ := t2_separation ne
  have refineAt (z : Seq) (hz : z ∈ region u \ G)
      (W : Set Seq) (hw : IsOpen W) (h : f z ∈ W) :
      ∃ w : Node f, (region w ⊆ region u ∧ u.depth < w.depth) ∧ f '' region w ⊆ W := by
    obtain ⟨n, sub⟩ := inside ((PiNat.isOpen_cylinder _ _ _).inter (hw.preimage hf))
      (show z ∈ region u ∩ f ⁻¹' W from ⟨hz.1, h⟩)
    let m := max n (u.depth + 1)
    have big : ¬ (f '' PiNat.cylinder z m).Countable :=
      fun c => hz.2 (mem_iUnion.mpr ⟨⟨_, PiNat.isOpen_cylinder _ _ _, c⟩,
        PiNat.self_mem_cylinder z m⟩)
    have lo := (PiNat.cylinder_anti z (le_max_left n (u.depth+1))).trans sub
    exact ⟨⟨z, m, big⟩, ⟨lo.trans inter_subset_left, le_max_right n (u.depth + 1)⟩,
      image_subset_iff.mpr (lo.trans inter_subset_right)⟩
  obtain ⟨w, hw, lw⟩ := refineAt x hx U op xU
  obtain ⟨v, hv, lv⟩ := refineAt y hy V op' yV
  refine ⟨fun b => if b then v else w, ?_, dis.mono lw lv⟩
  rintro (_|_)
  · exact hw
  · exact hv

/-- The perfect-set witness, constructed by splitting all the way
through an arbitrary Baire parametrization of the analytic set. -/
theorem analytic_injection {F : Set Seq} (an : AnalyticSet F) (big : ¬ F.Countable) :
    ∃ f : (ℕ → Bool) → Seq, Continuous f ∧ Function.Injective f ∧ range f ⊆ F := by
  classical
  rw [AnalyticSet] at an
  rcases an with rfl | ⟨f,hf,rfl⟩
  · exact (big countable_empty).elim
  have init : ¬ (f '' PiNat.cylinder (fun _ => (0 : ℕ)) 0).Countable := by
    intro h
    apply big
    apply h.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨x,fun _ lt => (Nat.not_lt_zero _ lt).elim,rfl⟩
  let root : Node f := ⟨_,_,init⟩
  choose nextNode grow apart using split hf
  let path (b : ℕ → Bool) (n : ℕ) : Node f :=
    Nat.rec root (fun k w => nextNode w (b k)) n
  have mono (b) : Antitone (fun n => region (path b n)) :=
    antitone_nat_of_succ_le fun n => (grow (path b n) (b n)).1
  have depth (b n) : n ≤ (path b n).depth := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (grow (path b n) (b n)).2)
  have same (b c n) (agree : ∀ i < n, b i = c i) : path b n = path c n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change nextNode (path b n) (b n) = nextNode (path c n) (c n)
      rw [ih (fun i hi => agree i (Nat.lt_succ_of_lt hi)), agree n n.lt_succ_self]
  let branch (b : ℕ → Bool) (i : ℕ) := (path b (i+1)).pt i
  have through (b n) : branch b ∈ region (path b n) := by
    intro i hi
    rcases le_total n (i+1) with le | le
    · exact (mono b le (PiNat.self_mem_cylinder _ _)) i hi
    · exact ((mono b le (PiNat.self_mem_cylinder _ _)) i (depth b (i+1))).symm
  have cont : Continuous branch := by
    apply continuous_pi
    intro i
    apply continuous_def.mpr
    intro U _
    apply isOpen_iff_forall_mem_open.mpr
    intro b hb
    refine ⟨PiNat.cylinder b (i+1), ?_, PiNat.isOpen_cylinder _ _ _, PiNat.self_mem_cylinder _ _⟩
    intro c hc
    change (path c (i+1)).pt i ∈ U
    rw [same c b _ hc]
    exact hb
  refine ⟨f ∘ branch, hf.comp cont, ?_, range_comp_subset_range _ _⟩
  intro b c eq
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := same b c n ih
    have hb : branch b ∈ region (nextNode (path b n) (b n)) := through b (n+1)
    have hc : branch c ∈ region (nextNode (path b n) (c n)) := he.symm ▸
      (show branch c ∈ region (nextNode (path c n) (c n)) from through c (n+1))
    have a := mem_image_of_mem f hb
    have d : f (branch b) ∈ f '' region (nextNode (path b n) (c n)) := ⟨_, hc, eq.symm⟩
    cases hb' : b n <;> cases hc' : c n <;> try rfl
    · rw [hb'] at a
      rw [hc'] at d
      exact (disjoint_left.mp (apart _) a d).elim
    · rw [hb'] at a
      rw [hc'] at d
      exact (disjoint_left.mp (apart _) d a).elim

/-- A Baire-domain version, convenient for actual names of new reals. -/
theorem analytic_baire_injection {F : Set Seq} (an : AnalyticSet F) (big : ¬ F.Countable) :
    ∃ f : Seq → Seq, Continuous f ∧ Function.Injective f ∧ range f ⊆ F := by
  classical
  obtain ⟨f, cont, inj, sub⟩ := analytic_injection an big
  let e : ℕ × ℕ ≃ ℕ := Classical.choice inferInstance
  let c (x : Seq) (n : ℕ) := decide ((e.symm n).2 = x (e.symm n).1)
  have hc : Continuous c := by
    refine continuous_pi fun n => ?_
    exact (continuous_of_discreteTopology (f := fun m : ℕ => decide ((e.symm n).2 = m))).comp
      (show Continuous (fun x : Seq => x (e.symm n).1) from continuous_apply _)
  have ic : Function.Injective c := by
    intro x y eq
    funext n
    have he := congrFun eq (e (n,x n))
    simpa [c] using he
  exact ⟨f ∘ c, cont.comp hc, inj.comp ic, (range_comp_subset_range _ _).trans sub⟩

end InfinitaryCombinatorics.MADTheory.EDCantor

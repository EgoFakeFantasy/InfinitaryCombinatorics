import InfinitaryCombinatorics.MAD.MarkedTraces
import InfinitaryCombinatorics.MAD.SelectorCenters
import InfinitaryCombinatorics.MAD.SelectorThinning

/-!
# A single selector tree carrying the member, trace and mark maps

For each trace choose one original member and record its bits alongside
its mark. Finiteness of the blocks extends the trace identity from the
finite supports to every path. Thin the whole parametrization once so
that every selected point belongs to its limiting member.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology Filter TopologicalSpace

variable {C : FinSequence ℕ} {I : Set ℕ} {S A : Set (Set ℕ)}

theorem trace_eq_of_finiteOnes {φ a : (ℕ → Bool) → ℕ → Bool}
    (cf : Continuous φ) (ca : Continuous a)
    (old : ∀ x ∈ FiniteOnes,
      {n | φ x n = true} = I ∩ R0.trace C {n | a x n = true}) (x : ℕ → Bool) :
    {n | φ x n = true} = I ∩ R0.trace C {n | a x n = true} := by
  let cut (k i : ℕ) := if i < k then x i else false
  have fin (k) : cut k ∈ FiniteOnes := by
    apply (finite_Iio k).subset
    intro i h
    change cut k i = true at h
    by_contra out
    simp [cut,show ¬ i < k from out] at h
  have lim : Tendsto cut atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
    exact (eventually_gt_atTop i).mono fun k hk => ite_eq_left hk
  have keep {f : (ℕ → Bool) → ℕ → Bool} (hf : Continuous f) (i : ℕ) :
      ∀ᶠ k in atTop, f (cut k) i = f x i := by
    have ev : Continuous (fun z => f z i) := (continuous_apply i).comp hf
    exact ((ev.tendsto x).comp lim) ((isOpen_discrete {f x i}).mem_nhds (mem_singleton _))
  ext n
  have row : ∀ᶠ k in atTop, ∀ i ∈ C.block n, a (cut k) i = a x i :=
    (C.finite n).eventually_all.mpr fun i _ => keep ca i
  obtain ⟨k,bit,bits⟩ := ((keep cf n).and row).exists
  have same : {i | a (cut k) i = true} ∩ C.block n =
      {i | a x i = true} ∩ C.block n := by
    ext i
    exact and_congr_left fun hi => by simp only [mem_ofPred,bits i hi]
  change φ x n = true ↔ _
  rw [← bit]
  refine (Set.ext_iff.mp (old _ (fin k)) n).trans ?_
  change n ∈ I ∧ ({i | a (cut k) i = true} ∩ C.block n).Nonempty ↔
    n ∈ I ∧ ({i | a x i = true} ∩ C.block n).Nonempty
  rw [same]

variable {K : Type} [TopologicalSpace K] [PolishSpace K]

/-- The trace and the member are both injective coordinates. The same
tree works for every path, including those outside the initial graph. -/
theorem marked_selector_of_centered (ha : ADFamily A) (mark : A → K)
    (cen : R0.Centered S) (many : ¬ S.Countable)
    (realize : ∀ s ∈ S, ∃ b ∈ A, s = I ∩ R0.trace C b) :
    ∃ (T : SelectorTree C A) (a φ : (ℕ → Bool) → ℕ → Bool) (ψ : (ℕ → Bool) → K),
      (∀ k, T.n k ∈ I) ∧ Continuous a ∧ Function.Injective a ∧
      Continuous φ ∧ Function.Injective φ ∧ Continuous ψ ∧
      (∀ x, {n | φ x n = true} = I ∩ R0.trace C {n | a x n = true}) ∧
      (∀ x k, a x (T.select x k) = true) ∧
      (∀ s, T.c s = {n | a (SelectorTree.word s) n = true}) ∧
      ∀ x ∈ FiniteOnes, ∃ b : A, {n | a x n = true} = b.val ∧ ψ x = mark b := by
  classical
  have rep (s : S) : ∃ b : A, s.val = I ∩ R0.trace C b.val := by
    obtain ⟨b,mem,eq⟩ := realize s.val s.property
    exact ⟨⟨b,mem⟩,eq⟩
  choose b hb using rep
  have : PolishSpace ((ℕ → Bool) × K) := by constructor
  let tag (s : S) : (ℕ → Bool) × K := (fun n => decide (n ∈ (b s).val),mark (b s))
  obtain ⟨D,φ,u,inf,cf,inj,cu,all,old⟩ := marked_common_of_centered cen many tag
  let a (x) := (u x).1
  have read (x) (hx : x ∈ FiniteOnes) :
      ∃ s : S, {n | φ x n = true} = s.val ∧ {n | a x n = true} = (b s).val ∧
        (u x).2 = mark (b s) := by
    obtain ⟨s,eq,hu⟩ := old x hx
    refine ⟨s,eq,?_,congrArg Prod.snd hu⟩
    ext n
    simp [a,hu,tag]
  have tr (x) : {n | φ x n = true} = I ∩ R0.trace C {n | a x n = true} := by
    refine trace_eq_of_finiteOnes (a := a) cf cu.fst ?_ x
    intro y hy
    obtain ⟨s,eq,eq',_⟩ := read y hy
    rw [eq,eq',hb]
  let f (x) := {n | a x n = true}
  have fi : Function.Injective f := by
    intro x y eq
    apply inj
    funext n
    apply Bool.eq_iff_iff.mpr
    have same : {i | φ x i = true} = {i | φ y i = true} :=
      (tr x).trans ((congrArg (fun t => I ∩ R0.trace C t) eq).trans (tr y).symm)
    exact Set.ext_iff.mp same n
  have ai : Function.Injective a := fun _ _ eq =>
    fi (congrArg (fun z : ℕ → Bool => {n | z n = true}) eq)
  have common (x) : D ⊆ I ∩ R0.trace C (f x) := (all x).trans (tr x).subset
  let c := f ∘ SelectorTree.word
  have center (s) : c s ∈ A := by
    obtain ⟨t,_,eq,_⟩ := read _ (SelectorTree.word_finite s)
    exact (show c s = (b t).val from eq).symm ▸ (b t).property
  obtain ⟨T,tc,tn⟩ := selector_tree_of_common (C := C) ha inf c center
    (fi.comp SelectorTree.word_injective)
    (fun s => (common (SelectorTree.word s)).trans inter_subset_right)
  obtain ⟨U,d,sub,cont,di,fin,uc,hit⟩ := T.thin_continuous (a := a) cu.fst (congrFun tc)
  refine ⟨U,a ∘ d,φ ∘ d,(fun x => (u (d x)).2),?_,cu.fst.comp cont,ai.comp di,
    cf.comp cont,inj.comp di,cu.snd.comp cont,(fun x => tr (d x)),hit,uc,?_⟩
  · intro k
    obtain ⟨m,eq⟩ := sub k
    rw [← eq]
    exact (common (fun _ => false) (tn m)).1
  intro x hx
  obtain ⟨s,_,eq,h⟩ := read _ ((fin x).mpr hx)
  exact ⟨b s,eq,h⟩

end InfinitaryCombinatorics.MADTheory

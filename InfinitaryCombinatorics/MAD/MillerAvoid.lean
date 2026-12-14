import InfinitaryCombinatorics.MAD.MillerSplitting

/-!
# Simultaneous avoidance below 𝔡

The threshold step in Guzmán, *There is a ⁺-Ramsey MAD family*,
Lemmas 21–22 and Claim 24. Rather than enumerate a front, observe that
an eventually bounded path for a **node-dependent** threshold lives
in a countable union of finitely branching fans. Then prune each split
by a single bound depending only on the depth.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
open Set Cardinal Invariants Forcing.MadMiller

variable {p q : Chart} {a b : Set ℕ}

def Trapped (H : List ℕ → ℕ) (x : ℕ → ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, x n ≤ H (path x n)

/-- The bound depends only on H, not on the exceptional prefix of x. -/
theorem trapped_bounded (H : List ℕ → ℕ) :
    ∃ g, ∀ x, Trapped H x → EventuallyLE x g := by
  classical
  let D (m : ℕ) := {x : ℕ → ℕ | ∀ n, x n ≤ max m (H (path x n))}
  have lev (m n : ℕ) : {s | ∃ x ∈ D m, path x n = s}.Finite := by
    induction n with
    | zero =>
      exact (finite_singleton []).subset (by rintro _ ⟨x,_,rfl⟩; rfl)
    | succ n ih =>
      refine (ih.biUnion fun s _ =>
        (finite_le_nat (max m (H s))).image (fun i => i :: s)).subset ?_
      rintro _ ⟨x,hx,rfl⟩
      exact mem_iUnion₂.mpr ⟨path x n,⟨x,hx,rfl⟩,x n,hx n,rfl⟩
  choose f hf using fun m n =>
    ((lev m n).image (fun s => max m (H s))).bddAbove
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range f)
  refine ⟨g,fun x ⟨N,hN⟩ => ?_⟩
  obtain ⟨m,hm⟩ := ((finite_lt_nat N).image x).bddAbove
  have hx : x ∈ D m := by
    intro n
    rcases lt_or_ge n N with h|h
    · exact (hm (mem_image_of_mem x h)).trans (le_max_left _ _)
    exact (hN _ h).trans (le_max_right _ _)
  refine EventuallyLE.trans ⟨0,fun n _ => (hx n).trans ?_⟩ (hg _ (mem_range_self m))
  exact hf _ _ (mem_image_of_mem _ (show path x n ∈ _ from ⟨x,hx,rfl⟩))

theorem escape_all {ι : Type} (size : #ι < dominatingNumber)
    (H : ι → List ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ x, g ≤ x → ∀ i, ¬ Trapped (H i) x := by
  choose f hf using fun i => trapped_bounded (H i)
  obtain ⟨g,hg⟩ := small_not_dominating (mk_range_le (f := f) |>.trans_lt size)
  exact ⟨g,fun x l i h => hg _ (mem_range_self i)
    (EventuallyLE.trans ⟨0,fun j _ => l j⟩ (hf i x h))⟩

theorem cut_by (p : Chart) (g : ℕ → ℕ) :
    ∃ q, Refines q p ∧ ∀ y, Through q y →
      ∃ x, g ≤ x ∧ range (p.labels x) ⊆ range y := by
  let D (s : List ℕ) := {i : ℕ | g s.length ≤ i}
  have hD (s) : (D s).Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    exact (Nat.not_succ_le_self m) ((le_max_right _ _).trans
      (hm (show max (g s.length) (m+1) ∈ D s from le_max_left (g s.length) (m+1))))
  obtain ⟨f,hf,step,root⟩ := select D hD
  refine ⟨p.comp f,⟨f,rfl⟩,?_⟩
  rintro y ⟨v,hy⟩
  let x := f.labels v
  have eq (n) : f.node (path v n) = path x n := by
    induction n with
    | zero => exact root
    | succ n ih => rw [path,step,ih,path]; rfl
  refine ⟨x,fun n => ?_,?_⟩
  · have h : g (f.node (path v n)).length ≤ x n := hf _ _
    rwa [eq,path_length] at h
  rintro _ ⟨n,rfl⟩
  have e : p.labels x n = (p.comp f).labels v n := by
    change p.dir (path x n) (x n) = p.dir (f.node (path v n)) (x n)
    rw [eq]
  rw [e]
  exact label_mem hy _

theorem Small.union (h : Small p a) (g : Small p b) : Small p (a ∪ b) := by
  obtain ⟨H,h⟩ := h
  obtain ⟨K,g⟩ := g
  exact ⟨_,h.union g⟩

/-- After one thinning, no branch is even almost covered by the union
of any finite subfamily of the supplied tests. -/
theorem avoid (rise : Rising p) {U : Set (Set ℕ)} (sm : #U < dominatingNumber)
    (bad : ∀ a ∈ U, Small p a) :
    ∃ q, Refines q p ∧ ∀ y, Through q y → ¬ InIdeal U (range y) := by
  classical
  have hD : ℵ₀ < dominatingNumber := aleph0_lt_boundingNumber.trans_le bounding_le_dominating
  have size : #(Finset U) < dominatingNumber := by
    rcases U.finite_or_infinite with h|h
    · haveI := h.to_subtype
      exact (show #(Finset U) ≤ ℵ₀ from mk_le_aleph0).trans_lt hD
    haveI := h.to_subtype
    rwa [mk_finset_of_infinite]
  let E (F : Finset U) := ⋃ x ∈ F, x.val
  have all (F : Finset U) : Small p (E F) := by
    induction F using Finset.induction_on with
    | empty =>
      have h : E ∅ = ∅ := by simp [E]
      rw [h]
      exact ⟨fun _ => 0,fun x => ⟨0,fun _ _ h => False.elim h⟩⟩
    | @insert a F hn ih =>
      rw [show E (insert a F) = a.val ∪ E F by simp only [E,Finset.set_biUnion_insert]]
      exact (bad _ a.property).union ih
  choose H hH using all
  obtain ⟨g,hg⟩ := escape_all size H
  obtain ⟨q,hq,yq⟩ := cut_by p g
  refine ⟨q,hq,?_⟩
  rintro y hy ⟨F,fin,sub,hs⟩
  have ff := fin.preimage (f := (Subtype.val : U → Set ℕ)) Subtype.val_injective.injOn
  let u := ff.toFinset
  obtain ⟨x,l,sx⟩ := yq y hy
  obtain ⟨k,hk⟩ := hs.bddAbove
  obtain ⟨n,hn⟩ := hH u x
  apply hg x l u
  refine ⟨max n (k+1),fun m lm => hn m ((le_max_left _ _).trans lm) ?_⟩
  have lb : m ≤ p.labels x m := (path_length x m).ge.trans (rise _ _)
  have hit : p.labels x m ∈ ⋃ a ∈ F, a := by
    by_contra miss
    exact (Nat.not_succ_le_self k) (((le_max_right _ _).trans lm).trans
      (lb.trans (hk ⟨sx (mem_range_self m),miss⟩)))
  obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp hit
  exact mem_iUnion₂.mpr ⟨⟨a,sub ha⟩,ff.mem_toFinset.mpr ha,h⟩

end InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart

import InfinitaryCombinatorics.MAD.PlusRoute
import InfinitaryCombinatorics.MAD.Abundance
import InfinitaryCombinatorics.MAD.Simultaneous

/-!
# The large-𝔞 case of Guzmán's ⁺-Ramsey MAD construction

We only need to schedule tree requests. For a single positive set, the
tree of all lists in that set recovers the requirement of literal
containment. A batch created at a tree stage gives infinitely many
different members, all following the same fresh word within the batch.
The distinctness of words is required **between** batches.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey
open Set Cardinal Invariants WeakTower Forcing.MadMiller

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {A : Set (Set ℕ)} {s : Set ℕ} {T : Set (List ℕ)}

/-- A pool may be an ideal, but the recursion only needs a dense
hereditary supply of infinite sets. -/
def Reservoir (pool : Set (Set ℕ)) : Prop :=
  ∀ s : Set ℕ, s.Infinite → ∃ z ⊆ s, z.Infinite ∧ ∀ a ⊆ z, a ∈ pool

variable {pool : Set (Set ℕ)}

theorem countable_rows (hi : s.Infinite) :
    ∃ C : Set (Set ℕ), R0.AlmostDisjoint C ∧ C.Countable ∧ ∀ a ∈ C, a ⊆ s := by
  obtain ⟨R,r,ad⟩ := ad_refine_lt_b (mk_nat.trans_lt aleph0_lt_boundingNumber)
    (fun _ => s) (fun _ => hi)
  have inj : Function.Injective R := by
    intro n m h
    by_contra hn
    exact (r m).2 (by simpa only [h,inter_self] using ad n m hn)
  refine ⟨range R,⟨infinite_range_of_injective inj,?_,?_⟩,countable_range _,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (r n).2
  · rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ ne
    exact ad n m (fun he => ne (congrArg R he))
  rintro _ ⟨n,rfl⟩
  exact (r n).1

theorem fill (st : Stage D M) (hx : PositiveSplitters (range X))
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (hr : Reservoir pool) (hs : ¬ InIdeal (family D M) s) :
    ∃ p, Extends D M p ∧ p.members ⊆ pool ∧
      p.members.Infinite ∧ ∀ a ∈ p.members, a ⊆ s := by
  obtain ⟨z,sub,hi,o,w,hz,hw⟩ := tagged_escape st hx sa hs
  obtain ⟨t,ts,ti,ok⟩ := hr z hi
  obtain ⟨C,hC,hc,l⟩ := countable_rows ti
  let p : Batch X :=
    ⟨C,hc,{w},countable_singleton _,fun a ha y hy yi =>
      ⟨y,Subset.rfl,yi,w,rfl,hz.mono (hy.trans ((l a ha).trans ts))⟩⟩
  have cross (b) (hb : b ∈ C) (a) (ha : a ∈ family D M) : (b ∩ a).Finite :=
    (o _ ha).subset (inter_subset_inter ((l b hb).trans ts) Subset.rfl)
  refine ⟨p,⟨?_,separate_insert st.sep (disjoint_singleton_left.mpr hw.notMem)⟩,
    fun a ha => ok a (l _ ha),hC.1,fun a ha => (l _ ha).trans (ts.trans sub)⟩
  rw [family_insert]
  change ADFamily (C ∪ family D M)
  constructor
  · rintro a (h | h)
    · exact hC.2.1 _ h
    exact st.ad.1 _ h
  rintro a (h | h) b (k | k) ne
  · exact hC.2.2 _ h _ k ne
  · exact cross _ h _ k
  · rw [inter_comm]
    exact cross _ k _ h
  exact st.ad.2 _ h _ k ne

def Rich (T : Set (List ℕ)) (A : Set (Set ℕ)) : Prop :=
  PositiveBranching A T → ∃ y : ℕ → ℕ, (∀ n, path y n ∈ T) ∧ {a ∈ A | a ⊆ range y}.Infinite

theorem at_tree (st : Stage D M) (hx : TreeSplitting (range X))
    (hy : PositiveSplitters (range X)) (sd : R0.splittingNumber ≤ dominatingNumber)
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (hp : Reservoir pool) (T : Set (List ℕ)) :
    ∃ p, Extends D M p ∧ p.members ⊆ pool ∧ ∀ A, family D (insert p M) ⊆ A → Rich T A := by
  by_cases h : PositiveBranching (family D M) T
  · obtain ⟨y,hr,ok⟩ := Chart.positive_branch st hx hy sd sa h
    obtain ⟨p,he,subp,hi,all⟩ := fill st hy sa hp ok
    refine ⟨p,he,subp,fun A sub _ => ⟨y,hr,hi.mono (fun a ha => ⟨sub ?_,all _ ha⟩)⟩⟩
    rw [family_insert]
    exact Or.inl ha
  refine ⟨WeakTower.skip X,st.skip,empty_subset _,fun A sub ht => False.elim (h ?_)⟩
  rw [family_insert] at sub
  exact ⟨ht.1,ht.2.1,fun t hm small =>
    ht.2.2 t hm (ideal_grow (subset_union_right.trans sub) small)⟩

theorem of_rich (ha : R0.AlmostDisjoint A) (hr : ∀ T, Rich T A) :
    CompletelySeparable A ∧ PlusRamsey A := by
  constructor
  · refine ⟨ha,fun s hs => ?_⟩
    let T := {t : List ℕ | ∀ i ∈ t, i ∈ s}
    have ht : PositiveBranching A T := by
      refine ⟨by simp [T],fun _ _ h l _ hi => h _ (l.subset hi),fun t h k => hs ?_⟩
      apply k.mono
      intro i hi j hj
      rcases List.mem_cons.mp hj with rfl | he
      · exact hi
      exact h _ he
    obtain ⟨x,hx,h⟩ := hr T ht
    obtain ⟨a,ha,sub⟩ := h.nonempty
    refine ⟨a,ha,sub.trans ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hx (i+1) _ (List.mem_cons_self)
  refine ⟨ha.2,fun T ht => ?_⟩
  obtain ⟨x,hx,h⟩ := hr T ht
  refine ⟨x,hx,fun hi => h ((ideal_traces_finite ha.2 hi).subset ?_)⟩
  rintro a ⟨hm,sub⟩
  exact ⟨hm,(ha.2.1 _ hm).mono (fun _ he => ⟨sub he,he⟩)⟩

/-- Retain a prescribed countably infinite AD seed in the large-𝔞 branch. -/
theorem extension_inside (sd : R0.splittingNumber ≤ dominatingNumber)
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (hp : Reservoir pool) (hd : D ⊆ pool) :
    ∃ A, D ⊆ A ∧ A ⊆ pool ∧ MAD A ∧ #A = 𝔠 ∧ CompletelySeparable A ∧ PlusRamsey A := by
  obtain ⟨X,hx,hy⟩ := joint_tree_splitters
  have ht : #(Set (List ℕ)) ≤ 𝔠 := by rw [mk_set,mk_list_eq_mk,mk_nat,two_power_aleph0]
  obtain ⟨A,sub,inside,had,h⟩ := WeakTower.run_inside X ht Rich ha hc hd
    (fun T _ st => at_tree st hy hx sd sa hp T)
  obtain ⟨cs,pr⟩ := of_rich had h
  exact ⟨A,sub,inside,cs.mad,cs.card,cs,pr⟩

theorem extension (sd : R0.splittingNumber ≤ dominatingNumber)
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable) :
    ∃ A, D ⊆ A ∧ MAD A ∧ #A = 𝔠 ∧ CompletelySeparable A ∧ PlusRamsey A := by
  have all : Reservoir univ := fun s hs => ⟨s,Subset.rfl,hs,fun _ _ => mem_univ _⟩
  obtain ⟨A,sub,_,ok⟩ := extension_inside sd sa ha hc all (subset_univ _)
  exact ⟨A,sub,ok⟩

/-- Corollary 25, with complete separability in the same tall ideal. -/
theorem in_tall_ideal (sd : R0.splittingNumber ≤ dominatingNumber)
    (sa : R0.splittingNumber ≤ almostDisjointnessNumber)
    {I : SetIdeal ℕ} (hi : I.Tall) :
    ∃ A : Set (Set ℕ), (∀ a ∈ A, I.Small (· ∈ a)) ∧ MAD A ∧ #A = 𝔠 ∧
      CompletelySeparable A ∧ PlusRamsey A := by
  let pool := {a : Set ℕ | I.Small (· ∈ a)}
  have hr : Reservoir pool := by
    intro s hs
    obtain ⟨z,l,inf,small⟩ := hi _ hs
    exact ⟨z,l,inf,fun a sub => I.subset_small small fun _ h => sub h⟩
  obtain ⟨z,_,inf,ok⟩ := hr univ infinite_univ
  obtain ⟨D,ha,hc,sub⟩ := countable_rows inf
  obtain ⟨A,_,inside,all⟩ := extension_inside sd sa ha hc hr (fun a ha => ok a (sub _ ha))
  exact ⟨A,fun _ h => inside h,all⟩

theorem continuum_branch (cs : CompletelySeparable A) (pr : PlusRamsey A)
    (h : PositiveBranching A T) :
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ T) ∧ #{a ∈ A | a ⊆ range x} = 𝔠 := by
  obtain ⟨x,hx,hp⟩ := pr.2 _ h
  exact ⟨x,hx,cs.many hp⟩

theorem of_s_le_d (sd : R0.splittingNumber ≤ dominatingNumber) :
    ∃ A : Set (Set ℕ), MAD A ∧ PlusRamsey A := by
  rcases lt_or_ge almostDisjointnessNumber R0.splittingNumber with lt|sa
  · obtain ⟨A,ha,_,hp⟩ := exists_of_a_lt_d (lt.trans_le sd)
    exact ⟨A,ha,hp⟩
  obtain ⟨D,ha,hc⟩ := countable_seed
  obtain ⟨A,_,h,_,_,hp⟩ := extension sd sa ha hc
  exact ⟨A,h,hp⟩

end InfinitaryCombinatorics.MADTheory.PlusRamsey

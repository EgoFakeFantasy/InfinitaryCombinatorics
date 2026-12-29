import Formalizations.KatetovMaximalMADSplitting.StageState
import Formalizations.KatetovMaximalMADSplitting.FreshBranch

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

variable {E : SIndex → Set ℕ} (a : Stage E)

/-- Reading a fresh branch gives actual inclusions for all scheduled bits
and all compatible old records, not just eventual statements on individual
rows. -/
structure BranchRead (J : SetIdeal ℕ) where
  mask : ℕ → Set ℕ
  positive : ∀ n, J.Positive (mask n)
  W : Set a.P
  Wsmall : #W < R0.splittingNumber
  one_mem : 1 ∈ W
  label : a.P → Label
  fresh : ∀ q ∈ W, ∀ l ∈ a.labels, ¬ l.Extends (label q)
  range_tail : ∀ q ∈ W, ∃ N, ∀ n ≥ N, mask n ⊆ range (a.M.repr q)
  bit_tail : ∀ q ∈ W, ∀ i : (label q).dom,
    ∃ N, ∀ n ≥ N, mask n ⊆ a.M.repr q '' side (E i.val) ((label q).bit i)
  primitive_tail : ∀ q ∈ W, ∀ h : a.P, ∀ l, (h.val,l) ∈ a.primitive →
    (label q).Extends l →
    ∃ N, (∀ n ≥ N, mask n ⊆ (a.M.repr q '' range (a.M.repr h))ᶜ) ∨
      (q*h ∈ W ∧ ∀ n ≥ N, mask n ⊆ a.M.repr q '' range (a.M.repr h))
  delete_tail : ∀ q ∈ W, ∀ C l, (C,l) ∈ a.small → (label q).Extends l →
    ∃ N, ∀ n ≥ N, mask n ⊆ (a.M.repr q '' C)ᶜ

variable (J : SetIdeal ℕ)
variable (hJ : ∀ C : Set ℕ, InIdeal a.family C → J.Small (· ∈ C))

noncomputable def Stage.taskLedger (hs : R0.splittingNumber = ℵ₁) : TaskLedger a.M J where
  primitive := {r | (r.1.val,r.2) ∈ a.primitive}
  small := a.small
  primitive_count := fun l => by
    let f : {p : a.P | (p.val,l) ∈ a.primitive} → {p : MapClass | (p,l) ∈ a.primitive} :=
      fun p => ⟨p.val.val,p.property⟩
    let _ : Countable {p : MapClass | (p,l) ∈ a.primitive} :=
      le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hs ▸ a.primitive_count l))
    exact Function.Injective.countable (f := f) (fun p q h => Subtype.ext (Subtype.ext (congrArg (fun r : {p : MapClass | (p,l) ∈ a.primitive} => r.val) h)))
  small_count := fun l =>
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (hs ▸ a.small_count l))
  small_image := fun C l hl q => hJ _ (reducedFamily_image a.M a.seeds q (a.small_ideal C l hl))

include hJ in
theorem Stage.fin_small {C : Set ℕ} (hC : C.Finite) : J.Small (· ∈ C) :=
  hJ C (inIdeal_of_finite _ hC)

noncomputable def Stage.rootNode (D : Set ℕ) (hD : J.Positive D) : Node a.M J E where
  mask := D ∩ range (a.M.repr 1)
  positive := by
    have hf : (D \ range (a.M.repr 1)).Finite := by
      apply (a.M.one_repr.image (univ : Set ℕ)).2.subset
      intro n hn
      exact ⟨⟨n,mem_univ _,rfl⟩,fun h => hn.2 (by simpa only [image_univ] using h)⟩
    have hforced : Forced J D (range (a.M.repr 1)) := a.fin_small J hJ hf
    exact possible_of_forced J hD hforced
  active := {1}
  contains_one := mem_singleton _
  range_contains q hq := by
    have he := mem_singleton_iff.mp hq
    subst q
    exact inter_subset_right
  label := fun _ => Label.empty
  bounded := fun _ => Or.inl rfl
  labelled := fun _ _ i => i.property.elim

include hJ in
theorem Stage.branchRead_exists (hs : R0.splittingNumber = ℵ₁) (ha : a.Small)
    (D : Set ℕ) (hD : J.Positive D)
    (hSplit : ∀ (n : Node a.M J E) q, q ∈ n.active → ∃ i, n.CanSplit a.M J E q i) :
    ∃ b : BranchRead a J, ∀ n, b.mask n ⊆ D := by
  classical
  let L := a.taskLedger J hJ hs
  let F := ledgerJobs a.M J E L hs (fun C h => a.fin_small J hJ h)
  let n := a.rootNode J hJ D hD
  let T := buildTree a.M J E F n (finite_singleton 1) hSplit
  obtain ⟨x,hx⟩ := T.fresh_branch a.M J E ha.1 a.labels (a.labels_small ha)
  let W := T.branchActive a.M J E x
  let lab := T.branchLabel a.M J E x
  let mask (n : ℕ) := (T.branchNode a.M J E x n).mask
  have hroot : T.branchNode a.M J E x 0 = n := buildTree_root _ _ _ _ _ _ _
  have hanti : Antitone mask := fun m n h => (T.branch_below a.M J E x h).1
  have serve {t : Task a.P} (m : ℕ)
      (ht : t ∈ requests a.M J E L (T.branchNode a.M J E x m)) :
      ∃ N, ∀ n ≥ N, Task.done a.M J E (T.branchNode a.M J E x n) t := by
    obtain ⟨k,hk⟩ := ledgerJobs_serves a.M J E L hs (fun C h => a.fin_small J hJ h)
      T (branchPrefix x m) ht
    refine ⟨max m k+1,fun n hn => ?_⟩
    exact hk (branchPrefix x n) (by rw [branchPrefix_length,branchPrefix_take x (by omega)])
      (by rw [branchPrefix_length,branchPrefix_length]; omega)
      (by rw [branchPrefix_length]; omega)
  refine ⟨⟨mask,fun n => (T.branchNode a.M J E x n).positive,W,
    hs.symm ▸ lt_aleph_one_iff.mpr (le_aleph0_iff_set_countable.mpr (T.branchActive_countable a.M J E x)),?_,lab,hx,?_,?_,?_,?_⟩,?_⟩
  · exact mem_iUnion.mpr ⟨0,(T.branchNode a.M J E x 0).contains_one⟩
  · intro q hq
    obtain ⟨m,hm⟩ := mem_iUnion.mp hq
    exact ⟨m,fun n hn => (T.branchNode a.M J E x n).range_contains q
      (T.branch_active_mono a.M J E x hn hm)⟩
  · intro q hq i
    obtain ⟨m,hm,hi⟩ := i.property
    have hh := T.branchLabel_extends a.M J E x q m hm
    obtain ⟨N,hN⟩ := serve (t := Task.cut (a.M.repr q '' side (E i.val)
      (((T.branchNode a.M J E x m).label q).bit ⟨i.val,hi⟩))) m
      (Or.inl ⟨q,hm,⟨i.val,hi⟩,rfl⟩)
    have hbit : ((T.branchNode a.M J E x m).label q).bit ⟨i.val,hi⟩ = (lab q).bit i :=
      (hh.choose_spec ⟨i.val,hi⟩).symm
    exact ⟨N,fun n hn => by simpa only [Task.done,hbit] using hN n hn⟩
  · intro q hq h l hl he
    have hl' : l ∈ a.labels := Or.inl ⟨(h.val,l),hl,rfl⟩
    obtain ⟨m,hm,he'⟩ := T.branchLabel_capture a.M J E x q l he (hx q hq l hl')
    obtain ⟨N,hN⟩ := serve (t := Task.decide q h) m (Or.inr (Or.inl ⟨q,hm,h,l,hl,he',rfl⟩))
    rcases hN N le_rfl with hneg|⟨hpos,hsub⟩
    · exact ⟨N,Or.inl (fun n hn => (hanti hn).trans hneg)⟩
    · exact ⟨N,Or.inr ⟨mem_iUnion.mpr ⟨N,hpos⟩,fun n hn => (hanti hn).trans hsub⟩⟩
  · intro q hq C l hl he
    have hl' : l ∈ a.labels := Or.inr ⟨(C,l),hl,rfl⟩
    obtain ⟨m,hm,he'⟩ := T.branchLabel_capture a.M J E x q l he (hx q hq l hl')
    exact serve (t := Task.cut ((a.M.repr q '' C)ᶜ)) m (Or.inr (Or.inr ⟨q,hm,C,l,hl,he',rfl⟩))
  · intro k
    apply (hanti (Nat.zero_le k)).trans
    change (T.branchNode a.M J E x 0).mask ⊆ D
    rw [hroot]
    exact inter_subset_left

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting

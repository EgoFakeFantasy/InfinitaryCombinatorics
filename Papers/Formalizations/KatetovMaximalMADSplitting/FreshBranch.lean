import Formalizations.KatetovMaximalMADSplitting.TreeHistory

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

def branchPrefix (x : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => x i.val)

theorem branchPrefix_length (x : ℕ → Bool) (n : ℕ) :
    (branchPrefix x n).length = n := by simp [branchPrefix]

theorem branchPrefix_take (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (branchPrefix x n).take m = branchPrefix x m := by
  apply List.ext_getElem
  · simp [List.length_take,branchPrefix_length,min_eq_left h]
  · intro i hi hi'
    simp [branchPrefix]

theorem branchPrefix_diff {x y : ℕ → Bool} (hne : x ≠ y) :
    ∃ n, branchPrefix x n ≠ branchPrefix y n := by
  by_contra! h
  apply hne
  funext i
  have eq := h (i+1)
  have hi : i < (branchPrefix x (i+1)).length := by simp [branchPrefix_length]
  have hj : i < (branchPrefix y (i+1)).length := by simp [branchPrefix_length]
  have e := congrArg (fun l : List Bool => l[i]?) eq
  change (branchPrefix x (i+1))[i]? = (branchPrefix y (i+1))[i]? at e
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at e
  simpa only [branchPrefix,List.getElem_ofFn,Option.some.injEq] using e

variable {P : Type} [Monoid P] (M : MapSystem P) (J : SetIdeal ℕ) (E : SIndex → Set ℕ)
variable {F : JobSpec M J E} (T : CompletedTree M J E F)

def CompletedTree.branchNode (x : ℕ → Bool) (n : ℕ) : Node M J E :=
  T.nodeAt (branchPrefix x n)

theorem CompletedTree.branch_below (x : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    Node.Strengthens M J E (T.branchNode M J E x n) (T.branchNode M J E x m) := by
  have h' := T.below (branchPrefix x n) m (by simpa [branchPrefix_length] using h)
  simpa only [CompletedTree.branchNode,branchPrefix_take x h] using h'

def CompletedTree.branchActive (x : ℕ → Bool) : Set P :=
  ⋃ n, (T.branchNode M J E x n).active

theorem CompletedTree.branchActive_countable (x : ℕ → Bool) :
    (T.branchActive M J E x).Countable := by
  exact countable_iUnion (fun n => (T.finite (branchPrefix x n)).countable)

theorem CompletedTree.branch_active_mono (x : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (T.branchNode M J E x m).active ⊆ (T.branchNode M J E x n).active :=
  (T.branch_below M J E x hmn).2.1

def CompletedTree.branchLabelDom (x : ℕ → Bool) (q : P) : Set SIndex :=
  {i | ∃ n, q ∈ (T.branchNode M J E x n).active ∧
    i ∈ ((T.branchNode M J E x n).label q).dom}

/-- The label on a branch is the union over stages at which the map is active.
The chosen membership stage for each coordinate does not affect its bit. -/
noncomputable def CompletedTree.branchLabel (x : ℕ → Bool) (q : P) : Label where
  dom := T.branchLabelDom M J E x q
  lower := by
    intro i j hij hj
    obtain ⟨n,hq,hm⟩ := hj
    exact ⟨n,hq,((T.branchNode M J E x n).label q).lower hij hm⟩
  bit i :=
    ((T.branchNode M J E x (Classical.choose i.property)).label q).bit
      ⟨i.val,(Classical.choose_spec i.property).2⟩

theorem CompletedTree.branchLabel_extends (x : ℕ → Bool) (q : P) (n : ℕ)
    (hq : q ∈ (T.branchNode M J E x n).active) :
    (T.branchLabel M J E x q).Extends ((T.branchNode M J E x n).label q) := by
  let sub : ((T.branchNode M J E x n).label q).dom ⊆
      (T.branchLabel M J E x q).dom := fun i hi => ⟨n,hq,hi⟩
  refine ⟨sub,fun i => ?_⟩
  let j : (T.branchLabel M J E x q).dom := ⟨i.val,sub i.property⟩
  let m := Classical.choose j.property
  have hm := Classical.choose_spec j.property
  change ((T.branchNode M J E x m).label q).bit ⟨i.val,hm.2⟩ =
    ((T.branchNode M J E x n).label q).bit i
  rcases le_total m n with h|h
  · obtain ⟨s,hs⟩ := (T.branch_below M J E x h).2.2 q hm.1
    exact (hs ⟨i.val,hm.2⟩).symm
  · obtain ⟨s,hs⟩ := (T.branch_below M J E x h).2.2 q hq
    exact hs i

theorem CompletedTree.branchLabel_countable (x : ℕ → Bool) (q : P)
    (hs : R0.splittingNumber = ℵ₁) :
    (T.branchLabel M J E x q).dom.Countable := by
  let A (n : ℕ) := ((T.branchNode M J E x n).label q).dom
  have hA : (⋃ n, A n).Countable :=
    countable_iUnion (fun n => Label.bounded_countable hs _ ((T.branchNode M J E x n).bounded q))
  exact hA.mono (fun i hi => by
    obtain ⟨n,_,hn⟩ := hi
    exact mem_iUnion.mpr ⟨n,hn⟩)

/-- Every strictly smaller compatible old label is already an initial
segment of a finite node label: use a coordinate beyond the old domain. -/
theorem CompletedTree.branchLabel_capture (x : ℕ → Bool) (q : P) (l : Label)
    (he : (T.branchLabel M J E x q).Extends l)
    (hn : ¬ l.Extends (T.branchLabel M J E x q)) :
    ∃ n, q ∈ (T.branchNode M J E x n).active ∧
      ((T.branchNode M J E x n).label q).Extends l := by
  have hdom : ¬ (T.branchLabel M J E x q).dom ⊆ l.dom := by
    intro hs
    have hEq := Label.eq_of_same_dom (Subset.antisymm hs he.choose) he
    rw [hEq] at hn
    exact hn (Label.extends_refl l)
  obtain ⟨i,hi,hil⟩ := not_subset.mp hdom
  obtain ⟨n,hq,hin⟩ := hi
  have hs : l.dom ⊆ ((T.branchNode M J E x n).label q).dom := by
    intro j hj
    have hji : j ≤ i := by
      by_contra hh
      exact hil (l.lower (le_of_not_ge hh) hj)
    exact ((T.branchNode M J E x n).label q).lower hji hin
  obtain ⟨u,hu⟩ := he
  obtain ⟨v,hv⟩ := T.branchLabel_extends M J E x q n hq
  refine ⟨n,hq,hs,fun j => ?_⟩
  exact (hv ⟨j.val,hs j.property⟩).symm.trans (hu j)

theorem CompletedTree.branchLabel_incompatible {x y : ℕ → Bool} (hne : x ≠ y)
    (q : P) (hx : q ∈ T.branchActive M J E x)
    (hy : q ∈ T.branchActive M J E y) :
    (T.branchLabel M J E x q).Incompatible (T.branchLabel M J E y q) := by
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  obtain ⟨b,hb⟩ := mem_iUnion.mp hy
  obtain ⟨d,hd⟩ := branchPrefix_diff hne
  let n := max d (max a b)
  have hax : a ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hby : b ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have hdx : d ≤ n := le_max_left _ _
  have hq := T.branch_active_mono M J E x hax ha
  have hq' := T.branch_active_mono M J E y hby hb
  have hdiff : branchPrefix x n ≠ branchPrefix y n := by
    intro he
    apply hd
    rw [← branchPrefix_take x hdx,← branchPrefix_take y hdx,he]
  have hi := T.separated (branchPrefix x n) (branchPrefix y n)
    (by simp [branchPrefix_length]) hdiff q hq hq'
  exact Label.incompatible_of_extends hi
    (T.branchLabel_extends M J E x q n hq)
    (T.branchLabel_extends M J E y q n hq')

/-- At most one branch can be read by a fixed old label at any fixed active
map. Counting the map-label pairs, not the length of the continuum, gives
a fresh branch even when c is singular. -/
theorem CompletedTree.fresh_branch (hp : #P < 𝔠) (R : Set Label) (hR : #R < 𝔠) :
    ∃ x : ℕ → Bool, ∀ q ∈ T.branchActive M J E x, ∀ l ∈ R,
      ¬ l.Extends (T.branchLabel M J E x q) := by
  classical
  by_contra! hn
  choose q hq l hl he using hn
  have hinj : Function.Injective (fun x => (q x, (⟨l x,hl x⟩ : R))) := by
    intro x y h
    by_contra hne
    have hqeq : q x = q y := congrArg Prod.fst h
    have hleq : l x = l y := congrArg (fun p : P × R => p.2.val) h
    have hi := T.branchLabel_incompatible M J E hne (q x) (hq x) (hqeq.symm ▸ hq y)
    have hy : (l x).Extends (T.branchLabel M J E y (q x)) := by
      rw [hqeq,hleq]
      exact he y
    obtain ⟨i,j,hij,hneq⟩ := Label.incompatible_of_extends hi (he x) hy
    exact hneq (congrArg (l x).bit (Subtype.ext hij))
  have hsmall : #(P × R) < 𝔠 := by
    rw [mk_prod,lift_id,lift_id]
    exact mul_lt_of_lt aleph0_le_continuum hp hR
  apply hsmall.not_ge
  simpa only [mk_arrow,lift_id,mk_bool,mk_nat,two_power_aleph0] using mk_le_of_injective hinj

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting

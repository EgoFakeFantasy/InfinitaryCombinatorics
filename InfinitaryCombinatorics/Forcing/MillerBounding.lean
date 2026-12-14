import InfinitaryCombinatorics.Forcing.MillerValues
import InfinitaryCombinatorics.Forcing.BoundingValues

/-! Read the ith digit below the ith successor of each split.
A common ground bound for countably many such readings lets us thin
every fan to infinitely many witnesses against the proposed bound. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Invariants Invariants.Relational Set Cardinal

variable {v : ℕ → ℕ → Algebra}

private structure Fan (v : ℕ → ℕ → Algebra) where
  tree : Poset
  node : List ℕ
  dir : ℕ ↪ ℕ
  children : ∀ i, dir i :: node ∈ tree.tree
  digit : ℕ → ℕ
  below : ℕ → Poset
  restrict : ∀ i, below i ≤ cut tree _ (children i)
  read : ∀ i, cone (below i) ≤ v i (digit i)

private theorem fan (hv : PartitionName v) (p : Poset) (s : List ℕ) (hs : s ∈ p.tree) :
    ∃ a : Fan v, a.tree = p ∧ s <:+ a.node := by
  obtain ⟨t,_,l,h⟩ := p.split _ hs
  let e := h.natEmbedding _
  let d : ℕ ↪ ℕ := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  have mem (i) : d i :: t ∈ p.tree := (e i).property
  have dec (i : ℕ) : ∃ q ≤ cut p _ (mem i), ∃ n, cone q ≤ v i n := by
    have full : cone (cut p _ (mem i)) ≤ ⨆ n, v i n := le_top.trans (hv.1 i).ge
    exact cone_le_iSup_iff.mp full _ le_rfl
  choose q r a ha using dec
  exact ⟨⟨p,t,d,mem,a,q,r,ha⟩,rfl,l⟩

private theorem read_tree (hv : PartitionName v) (p : Poset) :
    ∃ T : List ℕ → Fan v, (T []).tree = p ∧ ∀ s i,
      (T (i :: s)).tree = (T s).below i ∧
      (T s).dir i :: (T s).node <:+ (T (i :: s)).node := by
  choose get h using fan hv
  have mem (a : Fan v) (i : ℕ) : a.dir i :: a.node ∈ (a.below i).tree :=
    through_of_comparable fun _ m => (mem_of_le (a.restrict i) m).2
  let T : List ℕ → Fan v := List.rec (motive := fun _ => Fan v)
    (get p [] p.root) (fun i _ a => get _ _ (mem a i))
  exact ⟨T,(h _ _ p.root).1,fun s i => h _ _ (mem (T s) i)⟩

theorem preserves_unbounded {F : Set (ℕ → ℕ)} (hu : Relational.Unbounded EventuallyLE F)
    (hv : PartitionName v) : (⨅ x ∈ F, leStar (checkName Algebra x) v) = ⊥ := by
  classical
  apply cone_dense.detect
  rintro _ ⟨p,rfl⟩ le
  obtain ⟨T,root,branch⟩ := read_tree hv p
  obtain ⟨g,hg⟩ := countable_functions_bounded (countable_range fun s => (T s).digit)
  obtain ⟨x,hx,out⟩ : ∃ x ∈ F, ¬ EventuallyLE x g := by
    by_contra! bad
    exact hu ⟨g,bad⟩
  have many (s : List ℕ) (n : ℕ) : {i | n ≤ i ∧ (T s).digit i < x i}.Infinite := by
    intro finite
    obtain ⟨m,hm⟩ := finite.bddAbove
    obtain ⟨l,hl⟩ := hg _ (mem_range_self s)
    refine out ⟨max (max n (m+1)) l,fun i hi => le_trans ?_ (hl i ((le_max_right _ _).trans hi))⟩
    have a := (le_max_left _ _).trans hi
    exact le_of_not_gt fun lt => (Nat.not_succ_le_self m)
      (((le_max_right _ _).trans a).trans (hm (show i ∈ {j | n ≤ j ∧ (T s).digit j < x j}
        from ⟨(le_max_left _ _).trans a,lt⟩)))
  let e (s n) := (many s n).natEmbedding _
  let addr : List ℕ → List ℕ := List.rec (motive := fun _ => List ℕ) []
    (fun i s a => (e a s.length i).val :: a)
  let A s := T (addr s)
  let f s := (A s).node
  have sep : Separated f := fun s =>
    ⟨fun i => (A s).dir (e (addr s) s.length i).val,
      (A s).dir.injective.comp (Subtype.val_injective.comp (e (addr s) s.length).injective),
      fun i => (branch (addr s) (e (addr s) s.length i).val).2⟩
  have child (s : List ℕ) (i : ℕ) :
      (A (i :: s)).tree = (A s).below (e (addr s) s.length i).val := (branch _ _).1
  have sub (s : List ℕ) : fuse f sep s ≤ (A s).tree := by
    refine fuse_le fun w sw => ?_
    have anti : (A w).tree ≤ (A s).tree := by
      obtain ⟨a,rfl⟩ := sw
      induction a with
      | nil => exact le_rfl
      | cons i a ih =>
        rw [List.cons_append,child]
        exact ((A _).restrict _).trans ((cut_le _).trans ih)
    exact mem_of_le anti ((A w).tree.down ((A w).children 0) (List.suffix_cons _ _))
  have first : (A []).tree = p := root
  have dom := (cone_mono ((sub []).trans_eq first)).trans
    (le.trans ((iInf_le _ x).trans (iInf_le _ hx)))
  rw [leStar_ground x hv] at dom
  obtain ⟨r,hr,k,hk⟩ := cone_le_iSup_iff.mp dom _ le_rfl
  obtain ⟨q,qr,s,eq,hq⟩ := front_dense hr k
  obtain ⟨w,wq,i,wi⟩ := child_dense hq
  let j := e (addr s) s.length i
  have l := wi.trans (sub _)
  rw [child] at l
  have val := (cone_mono l).trans ((A s).read j.val)
  have nz := cone_pos w
  have pos : cone w ⊓ v j.val ((A s).digit j.val) ≠ ⊥ := by
    intro eqv
    exact nz (bot_unique ((le_inf le_rfl val).trans_eq eqv))
  have low : eventualTest k x j.val ((A s).digit j.val) :=
    event_of_compatible hv pos ((cone_mono (wq.trans qr)).trans (hk.trans (iInf_le _ j.val)))
  exact j.property.2.not_ge (low (eq ▸ j.property.1))

theorem bounding_one (b : boundingNumber = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Algebra)) ℵ₁ := by
  obtain ⟨F,hu,size⟩ := csInf_mem unboundedCardinals_nonempty
  refine ⟨⟨checkName Algebra '' F,mk_image_le.trans (size.trans b).le,
    forall_mem_image.mpr (fun x _ => check_partition x),?_⟩,fun _ s => small_bounded s⟩
  intro v hv
  have l : (⨅ w ∈ checkName Algebra '' F, leStar w v) ≤ ⨅ x ∈ F, leStar (checkName Algebra x) v :=
    le_iInf fun x => le_iInf fun hx =>
      (iInf_le _ _).trans (iInf_le _ (mem_image_of_mem _ hx))
  exact bot_unique (l.trans_eq (preserves_unbounded hu hv))

end InfinitaryCombinatorics.Forcing.MadMiller

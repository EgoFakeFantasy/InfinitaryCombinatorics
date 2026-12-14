import InfinitaryCombinatorics.Forcing.MadMiller

/-! Extract one unbounded labelling of the full countable splitting
skeleton from a name forced infinite on a nonzero part. Each set forced
to be almost missed forbids a marked superperfect subskeleton. This is
the Miller side of the weak fusion argument in Brendle–Yatabe (2005),
Lemma 2.2.3; actual extensions of Boolean conditions are used throughout. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set

variable {p q : Poset} {v : ℕ → Algebra} {f g : List ℕ → List ℕ}

theorem Separated.comp (hf : Separated f) (hg : Separated g) :
    Separated (f ∘ g) := by
  intro s
  obtain ⟨d,hd,fd⟩ := hf (g s)
  obtain ⟨e,he,ge⟩ := hg s
  exact ⟨d ∘ e,hd.comp he,fun i => (fd _).trans (hf.mono (ge i))⟩

private structure Step (p : Poset) (v : ℕ → Algebra) where
  tree : Poset
  below : tree ≤ p
  node : List ℕ
  dir : ℕ ↪ ℕ
  succ : ∀ i, dir i :: node ∈ tree.tree
  label : ℕ
  force : cone tree ≤ v label

private theorem next (hv : cone p ≤ infiniteValue v) (n : ℕ)
    (q : Poset) (l : q ≤ p) (s : List ℕ) (hs : s ∈ q.tree) :
    ∃ z : Step p v, z.tree ≤ q ∧ s <:+ z.node ∧ n ≤ z.label := by
  have h : cone (cut q s hs) ≤ ⨆ k ≥ n, v k :=
    (cone_mono ((cut_le hs).trans l)).trans (hv.trans (iInf_le _ n))
  obtain ⟨r,hr,k,hk⟩ := cone_le_iSup_iff.mp h _ le_rfl
  have nk : n ≤ k := by
    by_contra ne
    exact cone_pos r (bot_unique (hk.trans (iSup_le fun l => (ne l).elim)))
  have hv' : cone r ≤ v k := hk.trans (iSup_le fun _ => le_rfl)
  have st : s ∈ r.tree :=
    through_of_comparable fun _ m => (mem_of_le hr m).2
  obtain ⟨u,_,su,hi⟩ := r.split s st
  let e := hi.natEmbedding _
  have tq : r ≤ q := hr.trans (cut_le hs)
  exact ⟨⟨r,tq.trans l,u,⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩,
    fun i => (e i).property,k,hv'⟩,tq,su,nk⟩

/-- Along each address the deciding conditions get stronger. -/
structure Reading (p : Poset) (v : ℕ → Algebra) where
  tree : List ℕ → Poset
  node : List ℕ → List ℕ
  label : List ℕ → ℕ
  below : ∀ s, tree s ≤ p
  anti : ∀ {s t}, s <:+ t → tree t ≤ tree s
  mem : ∀ s, node s ∈ (tree s).tree
  sep : Separated node
  grow : ∀ s, s.length ≤ label s
  force : ∀ s, cone (tree s) ≤ v (label s)

theorem reading (hv : cone p ≤ infiniteValue v) : Nonempty (Reading p v) := by
  classical
  choose pick h using next hv
  let R : List ℕ → Step p v := List.rec (motive := fun _ => Step p v)
    (pick 0 p le_rfl [] p.root)
    (fun i s r => pick (s.length + 1) r.tree r.below (r.dir i :: r.node) (r.succ i))
  have branch (s : List ℕ) (i : ℕ) :
      (R (i :: s)).tree ≤ (R s).tree ∧
        (R s).dir i :: (R s).node <:+ (R (i :: s)).node ∧
          s.length + 1 ≤ (R (i :: s)).label :=
    h (s.length + 1) (R s).tree (R s).below _ ((R s).succ i)
  refine ⟨⟨fun s => (R s).tree,fun s => (R s).node,fun s => (R s).label,
    fun s => (R s).below,?_,?_,?_,?_,fun s => (R s).force⟩⟩
  · intro s t st
    obtain ⟨a,rfl⟩ := st
    induction a with
    | nil => exact le_rfl
    | cons i a ih => exact (branch (a ++ s) i).1.trans ih
  · exact fun s => (R s).tree.down ((R s).succ 0) (List.suffix_cons _ _)
  · exact fun s => ⟨(R s).dir,(R s).dir.injective,fun i => (branch s i).2.1⟩
  · rintro (_ | ⟨i,s⟩)
    · exact Nat.zero_le _
    exact (branch s i).2.2

/-- Forbid a superperfect subtree marked at every level by a sufficiently
late choice in the given ground set. The marked address may precede the
next split, a distinction needed for Miller trees. -/
def Sparse (k : List ℕ → ℕ) (a : Set ℕ) : Prop :=
  ∀ g : List ℕ → List ℕ, Separated g →
    ¬ ∀ s, ∃ t, t <:+ g s ∧ s.length ≤ t.length ∧ k t ∈ a

private theorem reach (h : Separated f) (s : List ℕ) (hp : q ≤ fuse f h s) (n : ℕ) :
    ∃ r ≤ q, ∃ t, n ≤ t.length ∧ r ≤ fuse f h t := by
  induction n generalizing s q with
  | zero => exact ⟨q,le_rfl,s,Nat.zero_le _,hp⟩
  | succ n ih =>
    obtain ⟨r,rq,t,nt,rt⟩ := ih _ hp
    obtain ⟨w,wr,i,wi⟩ := child_dense rt
    exact ⟨w,wr.trans rq,i :: t,Nat.succ_le_succ nt,wi⟩

theorem Reading.sparse (R : Reading p v) {a : Set ℕ} (ha : cone p ≤ finiteOn v a) :
    Sparse R.label a := by
  intro g hg h
  have sep := R.sep.comp hg
  let w := fuse (R.node ∘ g) sep []
  have wp : w ≤ p := fuse_le fun t _ => mem_of_le (R.below (g t)) (R.mem (g t))
  have hit : cone w ≤ meetValue v a := by
    refine le_iInf fun n => cone_le_iSup_iff.mpr ?_
    intro q hq
    obtain ⟨r,rq,s,ns,rs⟩ := reach sep [] hq n
    obtain ⟨t,tg,st,ht⟩ := h s
    have l : fuse (R.node ∘ g) sep s ≤ R.tree t :=
      fuse_le fun u su => mem_of_le (R.anti (tg.trans (hg.mono su))) (R.mem _)
    refine ⟨r,rq,R.label t,le_iSup_of_le (ns.trans (st.trans (R.grow t))) ?_⟩
    simpa [checkSubset,ht] using (cone_mono (rs.trans l)).trans (R.force t)
  rw [finiteOn_eq] at ha
  exact cone_pos w (bot_unique ((le_inf hit ((cone_mono wp).trans ha)).trans inf_compl_eq_bot.le))

end InfinitaryCombinatorics.Forcing.MadMiller

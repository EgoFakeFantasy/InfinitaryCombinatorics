import InfinitaryCombinatorics.Forcing.MathiasReal
import InfinitaryCombinatorics.Forcing.RelativeBounding

/-! Classical Mathias forcing over an arbitrary preorder. The finite
stem is decided. A reservoir is a subset name in the earlier completion
and only needs to be infinite below the first component. -/
namespace InfinitaryCombinatorics.Forcing.RelativeMathias
open Set

variable {P : Type} [Preorder P]

structure Stage (P : Type) [Preorder P] where
  base : P
  stem : Finset ℕ
  pool : ℕ → Completion P
  inf : cone base ≤ infiniteValue pool
  later : ∀ i ∈ stem, ∀ j ≤ i, pool j = ⊥

instance : Preorder (Stage P) where
  le q p := q.base ≤ p.base ∧ p.stem ⊆ q.stem ∧
    (∀ n, cone q.base ⊓ q.pool n ≤ p.pool n) ∧
    ∀ n ∈ q.stem, n ∉ p.stem → cone q.base ≤ p.pool n
  le_refl p := ⟨le_rfl,Finset.Subset.refl _,fun _ => inf_le_right,fun _ m h => (h m).elim⟩
  le_trans p q r h g := by
    refine ⟨h.1.trans g.1,g.2.1.trans h.2.1,fun n =>
      (le_inf (inf_le_left.trans (cone_mono h.1)) (h.2.2.1 n)).trans (g.2.2.1 n),?_⟩
    intro n m out
    by_cases e : n ∈ q.stem
    · exact (cone_mono h.1).trans (g.2.2.2 _ e out)
    exact (le_inf (cone_mono h.1) (h.2.2.2 _ m e)).trans (g.2.2.1 n)

noncomputable def ground (b : P) (p : Mathias.Poset) : Stage P := by
  classical
  refine ⟨b,p.stem,checkSubset _ p.pool,le_iInf fun k => ?_,?_⟩
  · obtain ⟨n,hn,l⟩ := Mathias.above p k
    exact le_iSup_of_le n (le_iSup_of_le l.le (by simp [checkSubset,hn]))
  intro i hi j ji
  have no : j ∉ p.pool := fun m => ji.not_gt (p.later i hi j m)
  simp [checkSubset,no]

theorem projection : IsProjection (Stage.base (P := P)) where
  mono _ _ l := l.1
  dense b := ⟨ground b (Classical.arbitrary _),le_rfl⟩
  lift p b l := ⟨⟨b,p.stem,p.pool,(cone_mono l).trans p.inf,p.later⟩,
    ⟨l,Finset.Subset.refl _,fun _ => inf_le_right,fun _ m h => (h m).elim⟩,le_rfl⟩

theorem thin (p : Stage P) {b : P} (l : b ≤ p.base) {x : ℕ → Completion P}
    (sub : x ≤ p.pool) (inf : cone b ≤ infiniteValue x) :
    ∃ q ≤ p, q.pool = x := by
  let q : Stage P := ⟨b,p.stem,x,inf,fun i hi j ji => bot_unique
    ((sub j).trans_eq (p.later i hi j ji))⟩
  exact ⟨q,⟨l,Finset.Subset.refl _,fun n => inf_le_right.trans (sub n),
    fun _ m h => (h m).elim⟩,rfl⟩

theorem extend (p : Stage P) (k : ℕ) : ∃ q ≤ p, ∃ n ≥ k, n ∈ q.stem := by
  obtain ⟨b,l,n,h⟩ := cone_le_iSup_iff.mp (p.inf.trans (iInf_le _ k)) p.base le_rfl
  have kn : k ≤ n := by
    by_contra no
    exact cone_pos b (bot_unique (h.trans (iSup_le fun e => (no e).elim)))
  have hit : cone b ≤ p.pool n := h.trans (iSup_le fun _ => le_rfl)
  let x (j : ℕ) := if n < j then p.pool j else ⊥
  have sub (j) : x j ≤ p.pool j := by unfold x; split <;> simp
  have inf : cone b ≤ infiniteValue x := by
    refine le_iInf fun m => ((cone_mono l).trans (p.inf.trans
      (iInf_le _ (max m (n+1))))).trans (iSup_le fun j => iSup_le fun hj => ?_)
    obtain ⟨mj,nj⟩ := max_le_iff.mp hj
    exact le_iSup_of_le j (le_iSup_of_le mj (if_pos (show n < j from nj)).ge)
  have later (i) (hi : i ∈ insert n p.stem) (j) (ji : j ≤ i) : x j = ⊥ := by
    rcases Finset.mem_insert.mp hi with rfl | old
    · exact if_neg ji.not_gt
    exact bot_unique ((sub j).trans_eq (p.later i old j ji))
  let q : Stage P := ⟨b,insert n p.stem,x,inf,later⟩
  refine ⟨q,⟨l,Finset.subset_insert _ _,fun j => inf_le_right.trans (sub j),?_⟩,
    n,kn,Finset.mem_insert_self _ _⟩
  intro j hj out
  have e := (Finset.mem_insert.mp hj).resolve_right out
  exact e.symm ▸ hit

noncomputable def generic (n : ℕ) : Completion (Stage P) :=
  ⨆ p : Stage P, ⨆ _ : n ∈ p.stem, cone p

theorem infinite : InfiniteName (generic (P := P)) := by
  intro k
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  obtain ⟨q,l,n,kn,m⟩ := extend r k
  exact ⟨q,l,n,le_iSup_of_le kn (le_iSup_of_le q (le_iSup_of_le m le_rfl))⟩

theorem membership (p : Stage P) {n : ℕ} (out : n ∉ p.stem) :
    cone p ⊓ generic n ≤ projection.embed (p.pool n) := by
  unfold generic
  refine (inf_iSup₂_eq (f := fun q : Stage P => fun _ : n ∈ q.stem => cone q) (cone p)).le.trans (iSup_le fun q => iSup_le fun m => ?_)
  apply Heyting.Regular.coe_le_coe.mp
  intro r hr
  have a : cone r ≤ cone p ⊓ cone q := cone_le.mpr hr
  apply cone_le.mp
  refine cone_le_of_dense fun s sr => ?_
  have l := (cone_mono sr).trans a
  obtain ⟨t,ts,tp⟩ := cone_compat.mp (fun z => cone_pos s
    (bot_unique ((le_inf le_rfl (l.trans inf_le_left)).trans_eq z)))
  obtain ⟨u,ut,uq⟩ := cone_compat.mp (fun z => cone_pos t
    (bot_unique ((le_inf le_rfl ((cone_mono ts).trans (l.trans inf_le_right))).trans_eq z)))
  exact ⟨u,ut.trans ts,projection.cone_embed.mpr
    ((ut.trans tp).2.2.2 n (uq.2.1 m) out)⟩

end InfinitaryCombinatorics.Forcing.RelativeMathias

import InfinitaryCombinatorics.Forcing.MathiasValues
import InfinitaryCombinatorics.Forcing.GroundValues

/-! A single Mathias generic is unsplit by all ground sets. Use pairs
of its points to obtain a dominating real. Any choice of the second
point works because reservoirs can be thinned to grow fast. -/
namespace InfinitaryCombinatorics.Forcing.Mathias
open Set Cardinal

abbrev Algebra := Completion Poset

noncomputable def generic (n : ℕ) : Algebra := ⨆ p : Poset, ⨆ _ : n ∈ p.stem, cone p

theorem decides {p : Poset} {n : ℕ} (h : n ∈ p.stem) : cone p ≤ generic n :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

theorem possible {p : Poset} {n : ℕ} (pos : cone p ⊓ generic n ≠ ⊥) (out : n ∉ p.stem) :
    n ∈ p.pool := by
  unfold generic at pos
  obtain ⟨q,h⟩ := positive_inf_join pos
  obtain ⟨m,h⟩ := positive_inf_join h
  obtain ⟨r,rp,rq⟩ := cone_compat.mp h
  exact rp.2.2 n (rq.1 m) out

theorem infinite : InfiniteName generic := by
  intro k
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨n,m,l⟩ := above q k
  exact ⟨addPoint q n m,addPoint_le m,n,le_iSup_of_le l.le
    (decides (Finset.mem_insert_self _ _))⟩

theorem thin {p : Poset} {X : Set ℕ} (sub : X ⊆ p.pool) (inf : X.Infinite) :
    ∃ q ≤ p, q.pool = X := by
  let q : Poset := ⟨p.stem,X,inf,fun i hi j hj => p.later _ hi _ (sub hj)⟩
  exact ⟨q,⟨Finset.Subset.refl _,sub,fun _ hi hn => (hn hi).elim⟩,rfl⟩

private theorem misses (p : Poset) (s : ℕ → Algebra) (h : ∀ n ∈ p.pool, s n = ⊥) :
    cone p ⊓ infiniteValue (fun n => generic n ⊓ s n) = ⊥ := by
  let k := p.stem.sup id + 1
  refine bot_unique ((inf_le_inf_left _ (iInf_le _ k)).trans ?_)
  rw [inf_iSup₂_eq]
  refine iSup_le fun n => iSup_le fun hn => ?_
  by_cases e : cone p ⊓ generic n = ⊥
  · exact (inf_le_inf_left _ inf_le_left).trans_eq e
  have out : n ∉ p.stem := fun m => (Nat.not_succ_le_self _)
    (hn.trans (Finset.le_sup (f := id) m))
  exact inf_le_right.trans (inf_le_right.trans_eq (h n (possible e out)))

theorem unsplit (X : Set ℕ) : splits generic (checkSubset Algebra X) = ⊥ := by
  classical
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ le
  by_cases large : (p.pool ∩ X).Infinite
  · obtain ⟨q,l,e⟩ := thin inter_subset_left large
    have m := misses q (fun n => (checkSubset Algebra X n)ᶜ) (by
      rw [e]
      exact fun n hn => by simp [checkSubset,hn.2])
    exact cone_pos q (bot_unique ((le_inf le_rfl
      ((cone_mono l).trans (le.trans inf_le_right))).trans_eq m))
  have fin : (p.pool ∩ X).Finite := not_not.mp large
  have inf : (p.pool \ X).Infinite := by
    apply (p.inf.diff fin).mono
    exact fun n hn => ⟨hn.1,fun x => hn.2 ⟨hn.1,x⟩⟩
  obtain ⟨q,l,e⟩ := thin diff_subset inf
  have m := misses q (checkSubset Algebra X) (by
    rw [e]
    exact fun n hn => by simp [checkSubset,hn.2])
  exact cone_pos q (bot_unique ((le_inf le_rfl
    ((cone_mono l).trans (le.trans inf_le_left))).trans_eq m))

theorem sparse (p : Poset) (f : ℕ → ℕ) :
    ∃ q ≤ p, ∀ i ∈ q.pool, ∀ j ∈ q.pool, i < j → ∀ n ≤ i, f n ≤ j := by
  let b (n : ℕ) := (Finset.range n).sup f
  let A (n : ℕ) := p.pool \ Iio (b n)
  let B (n : ℕ) : Poset := ⟨p.stem,A n,p.inf.diff (finite_Iio _),
    fun i hi j hj => p.later _ hi _ hj.1⟩
  have start : B 0 = p := by
    have e : A 0 = p.pool := by simp [A,b]
    have ext : ∀ t : Poset, t.stem = p.stem → t.pool = p.pool → t = p := by
      rintro ⟨_,_,_,_⟩ es ep
      cases p
      dsimp at es ep
      cases es
      cases ep
      rfl
    exact ext _ rfl e
  have dec : Antitone (fun n => (B n).pool) := by
    intro m n l j hj
    have t : b m ≤ b n := Finset.sup_mono (Finset.range_mono l)
    exact ⟨hj.1,fun u => hj.2 (lt_of_lt_of_le u t)⟩
  obtain ⟨q,l,_,tail⟩ := diagonal p B start dec
  refine ⟨q,l,fun i hi j hj ij n ni => ?_⟩
  have le : b (i+1) ≤ j := le_of_not_gt (tail i hi j hj ij).2
  exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le ni))).trans le

noncomputable def pairs (n j : ℕ) : Algebra :=
  ⨆ i ≥ n, ⨆ _ : i < j, generic i ⊓ generic j

theorem pairs_total (n : ℕ) : (⨆ j, pairs n j) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨i,hi,ni⟩ := above q n
  obtain ⟨j,hj,ij⟩ := above (addPoint q i hi) i
  have a : cone (addPoint q i hi) ≤ generic i := decides (Finset.mem_insert_self _ _)
  have b : cone (addPoint _ j hj) ≤ generic j := decides (Finset.mem_insert_self _ _)
  exact ⟨_,(addPoint_le hj).trans (addPoint_le hi),j,
    le_iSup_of_le i (le_iSup_of_le ni.le (le_iSup_of_le ij
      (le_inf ((cone_mono (addPoint_le hj)).trans a) b)))⟩

theorem dominates : ∃ v : ℕ → ℕ → Algebra, PartitionName v ∧
    ∀ f : ℕ → ℕ, leStar (checkName Algebra f) v = ⊤ := by
  choose v l total dis using fun n => refine_cover (pairs n) (pairs_total n)
  refine ⟨v,⟨total,dis⟩,fun f => ?_⟩
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun r _ => ?_
  obtain ⟨q,qr,grow⟩ := sparse r f
  let k := q.stem.sup id + 1
  refine ⟨q,qr,k,le_iInf fun n => le_iInf fun hn => le_iInf fun a => le_iInf fun j =>
    le_iInf fun bad => ?_⟩
  by_cases eq : f n = a
  · subst a
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra nz
    have pos : cone q ⊓ pairs n j ≠ ⊥ := fun e =>
      nz (bot_unique ((inf_le_inf_left _ (inf_le_right.trans (l n j))).trans_eq e))
    unfold pairs at pos
    obtain ⟨i,u⟩ := positive_inf_join pos
    obtain ⟨ni,u⟩ := positive_inf_join u
    obtain ⟨ij,u⟩ := positive_inf_join u
    have out (m) (hm : n ≤ m) : m ∉ q.stem :=
      fun mem => (Nat.not_succ_le_self _) ((hn.trans hm).trans (Finset.le_sup (f := id) mem))
    have hi : cone q ⊓ generic i ≠ ⊥ := fun e =>
      u (bot_unique ((inf_le_inf_left _ inf_le_left).trans_eq e))
    have hj : cone q ⊓ generic j ≠ ⊥ := fun e =>
      u (bot_unique ((inf_le_inf_left _ inf_le_right).trans_eq e))
    exact bad (grow i (possible hi (out i ni)) j (possible hj (out j (ni.trans ij.le))) ij n ni)
  simp [checkName,eq]

end InfinitaryCombinatorics.Forcing.Mathias

import InfinitaryCombinatorics.Forcing.PMadIn

/-!
# The generic MAD union inside an ideal

The finite generators of the new ideal need not be in the same old
condition. Use the **meet of the actual membership values**. For the
maximality test read an arbitrary Boolean name for a subset of ℕ under
the given condition, not only a name forced infinite by the top.
-/

namespace InfinitaryCombinatorics.Forcing.PMadIn
open Set MADTheory SetIdeal

abbrev Algebra (J : SetIdeal ℕ) := Completion (Condition J)

noncomputable def member (J : SetIdeal ℕ) (a : Set ℕ) : Algebra J :=
  ⨆ p : {p : Condition J // a ∈ p.val.fam}, cone p.val

noncomputable def small (J : SetIdeal ℕ) (b : Set ℕ) : Algebra J :=
  ⨆ F : {F : Set (Set ℕ) // F.Finite ∧ AlmostSubset b (⋃ a ∈ F, a)},
    ⨅ a ∈ F.val, member J a

variable {J : SetIdeal ℕ} {p : Condition J} {a b : Set ℕ}

theorem member_le (ha : a ∈ p.val.fam) : cone p ≤ member J a :=
  le_iSup_of_le ⟨p,ha⟩ le_rfl

theorem small_le (h : InIdeal p.val.fam b) : cone p ≤ small J b := by
  obtain ⟨F,hf,sub,le⟩ := h
  exact le_iSup_of_le ⟨F,hf,le⟩ (le_iInf fun a => le_iInf fun ha => member_le (sub ha))

theorem resolve {x y : Algebra J} (h : ∀ p : Condition J, cone p ≤ x →
    ∃ q ≤ p, cone q ≤ y) : x ≤ y := by
  change x.val ≤ y.val
  intro r hr
  exact cone_le.mp (cone_le_of_dense fun t l => h t ((cone_mono l).trans (cone_le.mpr hr)))

theorem realize (h : cone p ≤ member J a) : ∃ q ≤ p, a ∈ q.val.fam := by
  obtain ⟨r,rp,t,ht⟩ := cone_le_iSup_iff.mp h p le_rfl
  have c : Compatible r t.val := cone_compat.mp (fun e =>
    cone_pos r (bot_unique ((le_inf le_rfl ht).trans_eq e)))
  obtain ⟨q,qr,qt⟩ := c
  exact ⟨q,qr.trans rp,extends_of_le qt t.property⟩

theorem read {ι : Type} [Countable ι] [Nonempty ι] (v : ι → Algebra J) (p : Condition J) :
    ∃ q ≤ p, ∀ i, cone q ≤ v i ∨ cone q ≤ (v i)ᶜ := by
  obtain ⟨e,onto⟩ := exists_surjective_nat ι
  let w (i : ℕ) (b : Bool) : Algebra J := if b then v (e i) else (v (e i))ᶜ
  have part : PartitionName w := by
    refine ⟨fun i => ?_,fun i a b ne => ?_⟩
    · rw [iSup_bool_eq]
      exact sup_compl_eq_top
    cases a <;> cases b <;> simp_all only [w,Bool.false_eq_true,ite_false,ite_true,
      compl_inf_eq_bot,inf_compl_eq_bot,ne_eq,not_true_eq_false]
  obtain ⟨q,lp,f,dec⟩ := (closed J).decides part p
  refine ⟨q,lp,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := onto i
  have l := dec n
  cases hn : f n with
  | true => exact Or.inl (by simpa [w,hn] using l)
  | false => exact Or.inr (by simpa [w,hn] using l)

theorem yes {x : Algebra J} (e : cone p ≤ x ∨ cone p ≤ xᶜ)
    (ok : cone p ⊓ x ≠ ⊥) : cone p ≤ x := by
  rcases e with h|h
  · exact h
  exact (ok (bot_unique ((inf_le_inf_right x h).trans compl_inf_eq_bot.le))).elim

theorem maximal (ht : Tall J) (v : ℕ → Algebra J) :
    infiniteValue v ≤ ⨆ a, member J a ⊓ meetValue v a := by
  apply resolve
  intro p hp
  obtain ⟨q,qp,dec⟩ := read v p
  let s := {n | cone q ≤ v n}
  have hi : s.Infinite := by
    intro fin
    obtain ⟨m,hm⟩ := fin.bddAbove
    have pos : cone q ≤ ⨆ n ≥ m+1, v n :=
      (cone_mono qp).trans (hp.trans (iInf_le _ (m+1)))
    obtain ⟨n,hn⟩ := compatible_piece (cone_pos q) pos
    have hn' : m+1 ≤ n := by
      by_contra bad
      exact hn (by simp [bad])
    have mem : n ∈ s := yes (dec n) (by simpa [hn'] using hn)
    exact (Nat.not_succ_le_self m) (hn'.trans (hm mem))
  obtain ⟨r,rq,a,ha,hit⟩ := dense_hit ht q hi
  refine ⟨r,rq.trans qp,le_iSup_of_le a (le_inf (member_le ha) ?_)⟩
  apply le_iInf
  intro m
  obtain ⟨n,⟨hn,hna⟩,hlt⟩ := hit.exists_gt m
  refine le_iSup_of_le n (le_iSup_of_le hlt.le ?_)
  change cone r ≤ v n ⊓ checkSubset (Algebra J) a n
  exact le_inf ((cone_mono rq).trans hn) (by simp [checkSubset,hna])

structure GenericMAD (J : SetIdeal ℕ) : Prop where
  infinite : (⨆ A : {A : Set (Set ℕ) // A.Infinite}, ⨅ a ∈ A.val, member J a) = ⊤
  allowed : ∀ a, member J a ≠ ⊥ → a.Infinite ∧ J.Small (· ∈ a)
  ad : ∀ a b, a ≠ b → member J a ⊓ member J b ≠ ⊥ → (a ∩ b).Finite
  hits : ∀ v : ℕ → Algebra J, infiniteValue v ≤ ⨆ a, member J a ⊓ meetValue v a

theorem generic_mad (ht : Tall J) : GenericMAD J := by
  refine ⟨top_unique (resolve fun q _ => ⟨q,le_rfl,?_⟩),?_,?_,maximal ht⟩
  · exact le_iSup_of_le ⟨q.val.fam,q.val.ad.1⟩ (le_iInf fun a =>
      le_iInf fun ha => member_le ha)
  · intro a live
    obtain ⟨_,⟨s,rfl⟩,l⟩ := cone_dense.2 _ live
    obtain ⟨q,_,m⟩ := realize l
    exact ⟨q.val.ad.2.1 _ m,q.property _ m⟩
  · intro a b ne live
    obtain ⟨_,⟨s,rfl⟩,l⟩ := cone_dense.2 _ live
    obtain ⟨q,hq,ma⟩ := realize (l.trans inf_le_left)
    obtain ⟨r,hr,mb⟩ := realize ((cone_mono hq).trans (l.trans inf_le_right))
    exact r.val.ad.2.2 _ (extends_of_le hr ma) _ mb ne

end InfinitaryCombinatorics.Forcing.PMadIn

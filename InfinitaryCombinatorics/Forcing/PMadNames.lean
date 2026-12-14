import InfinitaryCombinatorics.Forcing.PMad

/-!
# Maximality of the P-MAD generic family

The family has variable Boolean membership values, not a fixed
ground index set of members all forced in at the top. Quantify over
all Boolean names for subsets of the naturals in the maximality test.
-/

namespace InfinitaryCombinatorics.Forcing.PMad
open Set MADTheory

theorem infinite_family :
    (⨆ A : {A : Set (Set ℕ) // A.Infinite}, ⨅ a ∈ A.val, member a) = ⊤ := by
  refine top_unique (refine_le fun p _ => ⟨p,le_rfl,?_⟩)
  exact le_iSup_of_le ⟨p.fam,p.ad.1⟩ (le_iInf fun a => le_iInf fun ha => mem_le ha)

theorem finite_out {a : Set ℕ} (h : a.Finite) : member a = ⊥ := by
  apply bot_unique
  exact iSup_le fun p => (p.val.ad.2.1 _ p.property h).elim

theorem almost_disjoint {a b : Set ℕ} (ne : a ≠ b)
    (h : member a ⊓ member b ≠ ⊥) : (a ∩ b).Finite := by
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := cone_dense.2 _ h
  obtain ⟨q,qp,ha⟩ := realize (hp.trans inf_le_left)
  obtain ⟨r,rq,hb⟩ := realize ((cone_mono qp).trans (hp.trans inf_le_right))
  exact r.ad.2.2 _ (extend rq ha) _ hb ne

/-- Once a bit has been decided, compatibility with its positive
side is enough to recover truth on the entire condition. -/
theorem decided_yes {p : Poset} {x : Algebra} (h : cone p ≤ x ∨ cone p ≤ xᶜ)
    (ok : cone p ⊓ x ≠ ⊥) : cone p ≤ x := by
  rcases h with h | h
  · exact h
  exact (ok (bot_unique ((inf_le_inf_right x h).trans compl_inf_eq_bot.le))).elim

/-- The density argument for maximality. A previously orthogonal
infinite set can itself be the next generator. -/
theorem hit_ground (p : Poset) {s : Set ℕ} (hi : s.Infinite) :
    ∃ q ≤ p, ∃ a ∈ q.fam, (s ∩ a).Infinite := by
  by_cases ho : s ∈ Orthogonal p.fam
  · have ad := ad_insert_orthogonal p.ad.2 hi ho
    exact ⟨add _ _ ad,add_le _ _ ad,s,mem_insert _ _,by simpa⟩
  by_contra h
  exact ho fun a ha => by_contra fun hit => h ⟨p,le_rfl,a,ha,hit⟩

/-- The antecedent is the actual Boolean value of infinitude; it
need not be the top. -/
theorem maximal (v : ℕ → Algebra) :
    infiniteValue v ≤ ⨆ a, member a ⊓ meetValue v a := by
  apply refine_le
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
    have mem : n ∈ s := decided_yes (dec n) (by simpa [hn'] using hn)
    exact (Nat.not_succ_le_self m) (hn'.trans (hm mem))
  obtain ⟨r,rq,a,ha,hit⟩ := hit_ground q hi
  refine ⟨r,rq.trans qp,le_iSup_of_le a (le_inf (mem_le ha) ?_)⟩
  apply le_iInf
  intro m
  obtain ⟨n,⟨hn,hna⟩,hlt⟩ := hit.exists_gt m
  refine le_iSup_of_le n (le_iSup_of_le hlt.le ?_)
  change cone r ≤ v n ⊓ checkSubset Algebra a n
  exact le_inf ((cone_mono rq).trans hn) (by simp [checkSubset,hna])

/-- Membership, AD and maximality with their full quantifiers. -/
def GenericMAD : Prop :=
  (⨆ A : {A : Set (Set ℕ) // A.Infinite}, ⨅ a ∈ A.val, member a) = ⊤ ∧
  (∀ a : Set ℕ, a.Finite → member a = ⊥) ∧
  (∀ a b, a ≠ b → member a ⊓ member b ≠ ⊥ → (a ∩ b).Finite) ∧
  ∀ v : ℕ → Algebra, infiniteValue v ≤ ⨆ a, member a ⊓ meetValue v a

theorem generic_mad : GenericMAD :=
  ⟨infinite_family,fun _ => finite_out,fun _ _ => almost_disjoint,maximal⟩

end InfinitaryCombinatorics.Forcing.PMad

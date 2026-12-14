import InfinitaryCombinatorics.Forcing.HappyFront
import InfinitaryCombinatorics.Forcing.UltraNames
import InfinitaryCombinatorics.Forcing.Reading
import InfinitaryCombinatorics.Forcing.Splitting

/-!
# Reading a Mathias front in an arbitrary complete Boolean algebra

Mathias, *Happy families*, §2. Passing from a front on old branches to
a statement about a possibly new real needs a proof: a single condition
need not determine an entire infinite set. We realize a compatible
pattern through every finite bound, not the countable intersection.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias
open Set SetIdeal

variable {J : SetIdeal ℕ} {D : Set (Condition J)} {s : Finset ℕ} {u : Set ℕ}
variable {B : Type} [CompleteBooleanAlgebra B] {x : ℕ → B} {b : B}

/-- The Boolean value that x lies in this Mathias neighbourhood. -/
noncomputable def inside (x : ℕ → B) (s : Finset ℕ) (u : Set ℕ) : B :=
  (⨅ i ∈ s, x i) ⊓ ⨅ i, ⨅ _ : i ∉ s, ⨅ _ : i ∉ u, (x i)ᶜ

theorem le_inside : b ≤ inside x s u ↔
    (∀ i ∈ s, b ≤ x i) ∧ (∀ i, i ∉ s → i ∉ u → b ≤ (x i)ᶜ) := by
  simp only [inside,le_inf_iff,le_iInf_iff]

noncomputable def meets (x : ℕ → B) (D : Set (Condition J)) : B :=
  ⨆ q ∈ D, inside x q.val.stem q.val.pool

/-- The dense-set test for Mathias genericity over the ground sets.
Using all dense sets or just downward closed dense sets is equivalent. -/
noncomputable def genericValue (J : SetIdeal ℕ) (x : ℕ → B) : B :=
  ⨅ D : Set (Condition J), ⨅ _ : DenseInOrder D, meets x D

theorem le_genericValue :
    b ≤ genericValue J x ↔ ∀ D : Set (Condition J), DenseInOrder D → b ≤ meets x D := by
  simp only [genericValue,le_iInf_iff]

theorem inside_meets {q : Condition J} (hq : q ∈ D) :
    inside x q.val.stem q.val.pool ≤ meets x D :=
  le_iSup_of_le q (le_iSup_of_le hq le_rfl)

theorem inside_mono {p q : Condition J} (l : q ≤ p) :
    inside x q.val.stem q.val.pool ≤ inside x p.val.stem p.val.pool := by
  obtain ⟨a,b'⟩ := le_inside.mp (le_rfl : inside x q.val.stem q.val.pool ≤ _)
  exact le_inside.mpr ⟨fun i m => a i (l.1 m),fun i hn out =>
    b' i (fun m => out (l.2.2 i m hn)) (fun g => out (l.2.1 g))⟩

/-- This is precisely the version with dense closed subsets of the
old forcing, as used in Mathias's original definition. -/
theorem le_generic_closed :
    b ≤ genericValue J x ↔ ∀ D : Set (Condition J),
      DenseInOrder D → IsLowerSet D → b ≤ meets x D := by
  constructor
  · exact fun h D hd _ => le_genericValue.mp h D hd
  intro h
  refine le_genericValue.mpr fun D hd => ?_
  let E := {q : Condition J | ∃ p ∈ D, q ≤ p}
  have dense : DenseInOrder E := by
    intro r
    obtain ⟨p,l,m⟩ := hd r
    exact ⟨p,l,p,m,le_rfl⟩
  have closed : IsLowerSet E := by
    rintro q p l ⟨v,m,u⟩
    exact ⟨v,m,l.trans u⟩
  refine (h E dense closed).trans (iSup_le fun q => iSup_le fun m => ?_)
  obtain ⟨p,hp,l⟩ := m
  exact (inside_mono l).trans (inside_meets hp)

/-- Local criteria are useful for names which need not be infinite
everywhere. This lemma makes no distributivity assumption. -/
theorem refine_le {b a : B}
    (h : ∀ c : B, c ≠ ⊥ → c ≤ b → ∃ d : B, d ≠ ⊥ ∧ d ≤ c ∧ d ≤ a) : b ≤ a := by
  have h' : b ≤ (aᶜ)ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra pos
    obtain ⟨d,hd,l,u⟩ := h _ pos inf_le_left
    exact hd (bot_unique ((le_inf u (l.trans inf_le_right)).trans inf_compl_eq_bot.le))
  rwa [compl_compl] at h'

/-- Realize simultaneously all finite initial patterns while preserving
the lower bound of infinitude. The realizing conditions may vary with k. -/
theorem finite_patterns (hb : b ≠ ⊥) (hi : b ≤ infiniteValue x) :
    ∃ z : Set ℕ, z.Infinite ∧ ∀ k : ℕ, ∃ d : B, d ≠ ⊥ ∧ d ≤ b ∧
      (∀ i ≤ k, i ∈ z → d ≤ x i) ∧ (∀ i ≤ k, i ∉ z → d ≤ (x i)ᶜ) := by
  let P := {c : B // c ≠ ⊥ ∧ c ≤ b}
  have step (n : ℕ) (p : P) :
      ∃ q : P, q.val ≤ p.val ∧ (q.val ≤ x n ∨ q.val ≤ (x n)ᶜ) ∧
        ∃ m ≥ n, q.val ≤ x m := by
    have h : p.val ⊓ (⨆ m ≥ n, x m) ≠ ⊥ := by
      rw [inf_eq_left.mpr (p.property.2.trans (hi.trans (iInf_le _ n)))]
      exact p.property.1
    obtain ⟨m,hm⟩ := positive_inf_join h
    obtain ⟨nm,hpos⟩ := positive_inf_join hm
    by_cases e : p.val ⊓ x m ⊓ x n = ⊥
    · exact ⟨⟨_,hpos,inf_le_left.trans p.property.2⟩,inf_le_left,
        .inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e)),m,nm,inf_le_right⟩
    exact ⟨⟨_,e,inf_le_left.trans (inf_le_left.trans p.property.2)⟩,
      inf_le_left.trans inf_le_left,.inl inf_le_right,m,nm,inf_le_left.trans inf_le_right⟩
  choose f hf bit large using step
  let a (k : ℕ) : P := Nat.rec ⟨b,hb,le_rfl⟩ f k
  have anti : Antitone (fun k => (a k).val) := antitone_nat_of_succ_le fun n => hf n (a n)
  let z := {i | ∃ k, (a k).val ≤ x i}
  refine ⟨z,?_,fun k => ⟨_,(a (k+1)).property.1,(a (k+1)).property.2,?_,?_⟩⟩
  · intro hfz
    obtain ⟨n,h⟩ := hfz.bddAbove
    obtain ⟨m,l,u⟩ := large (n+1) (a (n+1))
    exact Nat.not_succ_le_self n (l.trans (h (show m ∈ z from ⟨n+2,u⟩)))
  · rintro i il ⟨j,hj⟩
    rcases bit i (a i) with good | bad
    · exact (anti (Nat.succ_le_succ il)).trans good
    have m := (a (max j (i+1))).property.1
    exact (m (bot_unique ((le_inf ((anti (le_max_left _ _)).trans hj)
      ((anti (le_max_right _ _)).trans bad)).trans inf_compl_eq_bot.le))).elim
  · intro i il hn
    have h : (a (i+1)).val ≤ (x i)ᶜ :=
      (bit i (a i)).resolve_left fun m => hn ⟨i+1,m⟩
    exact (anti (Nat.succ_le_succ il)).trans h

/-- Give the full prefix witness for a possibly new infinite set. -/
theorem Front.read (h : Front D s u) (hi : b ≤ infiniteValue x)
    (hw : b ≤ inside x s u) : b ≤ meets x D := by
  apply refine_le
  intro c hc sub
  obtain ⟨z,hz,pat⟩ := finite_patterns hc (sub.trans hi)
  obtain ⟨yes,no⟩ := le_inside.mp (sub.trans hw)
  have hz' : z \ s ⊆ u := by
    intro i m
    by_contra out
    obtain ⟨d,hd,l,a,_⟩ := pat i
    exact hd (bot_unique ((le_inf (a _ le_rfl m.1) (l.trans (no i m.2 out))).trans
      inf_compl_eq_bot.le))
  obtain ⟨t,ht,q,hq,eq,pool⟩ := h _ hz' (hz.diff (Finset.finite_toSet s))
  let m := (s ∪ t).sup id
  obtain ⟨d,hd,l,a,r⟩ := pat m
  refine ⟨d,hd,l,le_trans ?_ (inside_meets hq)⟩
  rw [eq,le_inside]
  constructor
  · intro i mi
    rcases Finset.mem_union.mp mi with g | g
    · exact l.trans (yes i g)
    · exact a _ (Finset.le_sup (f := id) mi) (ht.1 g).1
  · intro i out miss
    have hs : i ∉ s := fun g => out (Finset.mem_union_left _ g)
    have ht' : i ∉ t := fun g => out (Finset.mem_union_right _ g)
    by_cases small : i ≤ m
    · apply r _ small
      intro g
      have hzi : i ∈ z \ s := ⟨g,hs⟩
      exact miss (pool ⟨hz' hzi,fun j hj => ht.2 j hj _ hzi ht'⟩)
    exact l.trans (no i hs (fun g => miss (pool ⟨g,fun j hj =>
      lt_of_le_of_lt (Finset.le_sup (f := id) (Finset.mem_union_right s hj))
        (lt_of_not_ge small)⟩)))

/-- A branch all of whose points outside an old finite set are known
to be in u, with the finite part left undecided. -/
theorem read_subsets (h : ∀ t ⊆ s, Front D t u) (hi : b ≤ infiniteValue x)
    (hw : ∀ i, i ∉ s → i ∉ u → b ≤ (x i)ᶜ) : b ≤ meets x D := by
  classical
  apply refine_le
  intro c hc sub
  obtain ⟨z,_,pat⟩ := finite_patterns hc (sub.trans hi)
  obtain ⟨d,hd,l,a,r⟩ := pat (s.sup id)
  let t := s.filter (· ∈ z)
  refine ⟨d,hd,l,(h t (Finset.filter_subset _ _)).read (l.trans (sub.trans hi))
    (le_inside.mpr ⟨?_,?_⟩)⟩
  · intro i m
    obtain ⟨his,hiz⟩ := Finset.mem_filter.mp m
    exact a i (Finset.le_sup (f := id) his) hiz
  · intro i hn out
    by_cases g : i ∈ s
    · exact r i (Finset.le_sup (f := id) g) (fun hz => hn (Finset.mem_filter.mpr ⟨g,hz⟩))
    exact l.trans (sub.trans (hw i g out))

end InfinitaryCombinatorics.Forcing.HappyMathias

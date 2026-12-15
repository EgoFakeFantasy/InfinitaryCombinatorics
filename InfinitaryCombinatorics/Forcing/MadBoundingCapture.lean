import InfinitaryCombinatorics.Forcing.MadBoundingTree

/-!
# A one-member bounding step

The supply lemma for the construction of the non-⁺-Ramsey
indestructible family in Guzmán, *There is a ⁺-Ramsey MAD family*,
Proposition 36. The conclusion concerns one new member of the
ground family, not a set chosen in a forcing extension.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Set MADTheory MADTheory.BranchFans

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B} {A : Set (Set ℕ)}
  {a : Set ℕ}

theorem Absorbs.add {z : Set ℕ} (ha : Absorbs a) (hz : z ∈ Orthogonal branches) :
    Absorbs (a ∪ z) := by
  intro x hi
  have inf : (a ∩ ray x).Infinite := by
    intro fin
    rw [union_inter_distrib_right] at hi
    exact hi (fin.union (hz _ ⟨x,rfl⟩))
  exact (ha x inf).trans subset_union_left

/-- A ground tree which absorbs its recurrent rays may be united with
one freshly chosen set meeting every ray only finitely. -/
theorem add_core (hb : OmegaBounding B) (hp : p ≠ ⊥) (hc : A.Countable)
    (miss : ∀ b ∈ A, p ≤ finiteOn v b) (ho : a ∈ Orthogonal A)
    (closed : Absorbs a) (h : ∀ n, p ≤ meetValue v (near a n)) :
    ∃ z ∈ Orthogonal A, Absorbs z ∧ p ⊓ meetValue v z ≠ ⊥ := by
  by_cases got : p ⊓ meetValue v a = ⊥
  · have m : ∀ b ∈ insert a A, p ≤ finiteOn v b := by
      rintro b hb'
      rcases mem_insert_iff.mp hb' with rfl|hh
      · rw [finiteOn_eq]
        exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr got)
      exact miss _ hh
    obtain ⟨z,hz,ok,hit⟩ := capture_near hb hp (hc.insert a) (mem_insert _ _) closed m h
    refine ⟨a ∪ z,fun b h' => ?_,closed.add ok,fun e => hit
      (bot_unique ((inf_le_inf_left _ (meetValue_mono subset_union_right)).trans_eq e))⟩
    rw [union_inter_distrib_right]
    exact (ho _ h').union (hz _ (mem_insert_of_mem _ h'))
  exact ⟨a,ho,closed,got⟩

/-- When there is no earlier approach case, discard the long cones of
all earlier members with a single strengthening. -/
theorem away (hb : OmegaBounding B) (hp : p ≠ ⊥) (hc : A.Countable) (ne : A.Nonempty)
    (none' : ∀ a ∈ A, p ⊓ (⨅ n, meetValue v (near a n)) = ⊥) :
    ∃ q ≤ p, q ≠ ⊥ ∧ ∀ a ∈ A, ∃ n, q ⊓ meetValue v (near a n) = ⊥ := by
  obtain ⟨a,rfl⟩ := hc.exists_eq_range ne
  have cov (i : ℕ) : p ≤ ⨆ n, (meetValue v (near (a i) n))ᶜ := by
    rw [← compl_iInf]
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (none' _ (mem_range_self i)))
  obtain ⟨q,l,nz,f,hf⟩ := clip hb hp _ cov
  refine ⟨q,l,nz,?_⟩
  rintro _ ⟨i,rfl⟩
  refine ⟨f i,disjoint_iff.mp (le_compl_iff_disjoint_right.mp ?_)⟩
  refine (hf i).trans (iSup_le fun k => iSup_le fun hk => compl_le_compl (meetValue_mono ?_))
  rintro j ⟨t,ht,he,hj⟩
  exact ⟨t,ht,hk.trans he,hj⟩

theorem extend (hb : OmegaBounding B) (hp : p ≠ ⊥) (hc : A.Countable)
    (ne : A.Nonempty) (closed : ∀ a ∈ A, Absorbs a)
    (inf : p ≤ infiniteValue v) (miss : ∀ a ∈ A, p ≤ finiteOn v a) :
    ∃ z ∈ Orthogonal A, Absorbs z ∧ p ⊓ meetValue v z ≠ ⊥ := by
  by_cases high : ∀ a ∈ A, p ⊓ (⨅ n, meetValue v (near a n)) = ⊥
  · by_cases grow : ∀ t, p ⊓ live v t ≤ ⨆ k, live v (k :: t)
    · obtain ⟨q,l,nz,out⟩ := away hb hp hc ne high
      obtain ⟨r,le,ok,d,step⟩ := finite_step hb nz
        (fun t => (inf_le_inf_right _ l).trans (grow t))
      have ho : core r v d ∈ Orthogonal A := by
        intro a ha
        obtain ⟨n,hn⟩ := out a ha
        exact core_finite d (bot_unique ((inf_le_inf_right _ le).trans_eq hn))
      obtain ⟨z,hz,h,hit⟩ := add_core hb ok hc (fun a ha => le.trans (l.trans (miss a ha)))
        ho (absorbs_core _ _ _) (near_core (le.trans (l.trans inf)) step)
      exact ⟨z,hz,h,fun e => hit
        (bot_unique ((inf_le_inf_right _ (le.trans l)).trans_eq e))⟩
    push Not at grow
    obtain ⟨t,stop⟩ := grow
    let j := ⨆ k, live v (k :: t)
    let q := (p ⊓ live v t) ⊓ jᶜ
    have nz : q ≠ ⊥ := by
      intro bad
      have l : p ⊓ live v t ≤ (jᶜ)ᶜ := le_compl_iff_disjoint_right.mpr
        (disjoint_iff.mpr bad)
      rw [compl_compl] at l
      exact stop l
    have l : q ≤ p := inf_le_left.trans inf_le_left
    have u (i) : q ⊓ live v (i :: t) = ⊥ := by
      refine bot_unique ((le_inf (inf_le_left.trans (show q ≤ jᶜ from inf_le_right))
        (inf_le_right.trans (le_iSup (fun k => live v (k :: t)) i))).trans compl_inf_eq_bot.le)
    obtain ⟨r,le,ok,z,ho,hit,off⟩ := capture hb nz hc ne (fun a ha => l.trans (miss a ha))
      _ (terminal (inf_le_left.trans inf_le_right) u)
    refine ⟨z,ho,Absorbs.off ?_,fun e =>
      ok (bot_unique ((le_inf (le.trans l) hit).trans_eq e))⟩
    rintro _ ⟨x,rfl⟩
    exact off _ (miss_spread t x)
  push Not at high
  obtain ⟨a,ha,h⟩ := high
  obtain ⟨z,ho,hz,hit⟩ := capture_near hb h hc ha (closed a ha)
    (fun b h' => inf_le_left.trans (miss b h')) (fun n => inf_le_right.trans (iInf_le _ n))
  exact ⟨z,ho,Absorbs.off hz,fun e =>
    hit (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq e))⟩

end InfinitaryCombinatorics.Forcing.MadBounding

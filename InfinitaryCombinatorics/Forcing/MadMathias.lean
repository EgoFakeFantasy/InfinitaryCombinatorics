import InfinitaryCombinatorics.Forcing.Reading
import InfinitaryCombinatorics.Forcing.IdealNames

/-! Mathias forcing for the dual of a generated ideal, on a positive
ground set. Reservoirs are co-small inside the support, not arbitrary
positive sets. The Boolean name of the union of the stems has exactly
the small sets of the restriction as its ground orthogonal ideal.

For the filter convention see O. Guzmán, M. Hrušák and A. Martínez-Celis,
*Canjar Filters*, §1. We take the dense presentation in which
the reservoir is above the stem. -/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set Cardinal

variable {A : Set (Set ℕ)} {u s : Set ℕ} {n : ℕ}

/-- The order is the usual Mathias extension with an end-extending stem.
The stem and the remaining reservoir both live on the chosen support. -/
structure Poset (A : Set (Set ℕ)) (u : Set ℕ) where
  stem : Finset ℕ
  pool : Set ℕ
  inside : (stem : Set ℕ) ⊆ u
  subset : pool ⊆ u
  small : InIdeal A (u \ pool)
  later : ∀ i ∈ stem, ∀ j ∈ pool, i < j

instance : PartialOrder (Poset A u) where
  le p q := q.stem ⊆ p.stem ∧ p.pool ⊆ q.pool ∧ ∀ i ∈ p.stem, i ∉ q.stem → i ∈ q.pool
  le_refl p := ⟨Finset.Subset.refl _,Subset.rfl,fun _ hi hn => (hn hi).elim⟩
  le_trans p q r h k := by
    refine ⟨k.1.trans h.1,h.2.1.trans k.2.1,fun i hi hn => ?_⟩
    by_cases m : i ∈ q.stem
    · exact k.2.2 i m hn
    exact k.2.1 (h.2.2 i hi m)
  le_antisymm p q h k := by
    have es := Finset.Subset.antisymm h.1 k.1
    have ep := Set.Subset.antisymm h.2.1 k.2.1
    cases p
    cases q
    dsimp at es ep
    cases es
    cases ep
    rfl

def first (A : Set (Set ℕ)) (u : Set ℕ) : Poset A u :=
  ⟨∅,u,by simp,Subset.rfl,by simpa using inIdeal_of_finite A (finite_empty (α := ℕ)),by simp⟩

instance : Nonempty (Poset A u) := ⟨first A u⟩

theorem centered (s : Finset ℕ) : Centered {p : Poset A u | p.stem = s} := by
  classical
  intro F sub
  induction F using Finset.induction_on with
  | empty => exact ⟨first A u,by simp⟩
  | @insert p F _ ih =>
    have hp : p.stem = s := sub (Finset.mem_insert_self _ _)
    have old : (F : Set (Poset A u)) ⊆ {q | q.stem = s} :=
      fun _ h => sub (Finset.mem_insert_of_mem h)
    obtain ⟨r,hr⟩ := ih old
    let q : Poset A u := ⟨p.stem,p.pool ∩ r.pool,p.inside,
      inter_subset_left.trans p.subset,(p.small.union r.small).mono (by
        intro n hn
        by_cases h : n ∈ p.pool
        · exact Or.inr ⟨hn.1,fun m => hn.2 ⟨h,m⟩⟩
        exact Or.inl ⟨hn.1,h⟩),fun i hi j hj => p.later i hi j hj.1⟩
    refine ⟨q,fun z hz => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨Finset.Subset.refl _,inter_subset_left,fun _ h nh => (nh h).elim⟩
    have ez : z.stem = p.stem := (show z.stem = s from old hz).trans hp.symm
    exact ⟨ez.subset,inter_subset_right.trans (hr z hz).2.1,
      fun _ h nh => (nh (ez.ge h)).elim⟩

theorem sigmaCentered (A : Set (Set ℕ)) (u : Set ℕ) : SigmaCentered (Poset A u) := by
  obtain ⟨t,sur⟩ := exists_surjective_nat (Finset ℕ)
  refine ⟨fun n => {p | p.stem = t n},fun n => centered _,fun p => ?_⟩
  obtain ⟨n,e⟩ := sur p.stem
  exact ⟨n,e.symm⟩

theorem ccc (A : Set (Set ℕ)) (u : Set ℕ) : ChainCondition ℵ₁ (Completion (Poset A u)) :=
  (sigmaCentered A u).sigmaLinked.knaster.ccc.completion

theorem avoid (p : Poset A u) (hs : InIdeal A (u ∩ s)) :
    ∃ q ≤ p, q.stem = p.stem ∧ Disjoint q.pool s := by
  let q : Poset A u := ⟨p.stem,p.pool \ s,p.inside,
    diff_subset.trans p.subset,(p.small.union hs).mono (by
      intro i hi
      by_cases h : i ∈ s
      · exact Or.inr ⟨hi.1,h⟩
      exact Or.inl ⟨hi.1,fun m => hi.2 ⟨m,h⟩⟩),fun i hi j hj => p.later i hi j hj.1⟩
  exact ⟨q,⟨Finset.Subset.refl _,diff_subset,fun _ h nh => (nh h).elim⟩,
    rfl,disjoint_sdiff_left⟩

/-- Trim any dual-filter reservoir without changing the finite stem. -/
theorem normalize {t : Finset ℕ} {v : Set ℕ} (sub : (t : Set ℕ) ⊆ u)
    (hv : InIdeal A (u \ v)) :
    ∃ p : Poset A u, p.stem = t ∧ p.pool ⊆ v := by
  obtain ⟨k,hk⟩ := t.finite_toSet.bddAbove
  let p : Poset A u := ⟨t,(u ∩ v) \ Iic k,sub,diff_subset.trans inter_subset_left,
    (hv.union (inIdeal_of_finite _ (finite_Iic k))).mono (by
      intro i hi
      by_cases h : i ∈ Iic k
      · exact Or.inr h
      exact Or.inl ⟨hi.1,fun m => hi.2 ⟨⟨hi.1,m⟩,h⟩⟩),
    fun _ hi _ hj => lt_of_le_of_lt (hk hi) (lt_of_not_ge hj.2)⟩
  exact ⟨p,rfl,diff_subset.trans inter_subset_right⟩

theorem take_point {p : Poset A u} (hn : n ∈ p.pool) :
    ∃ q ≤ p, n ∈ q.stem := by
  let q : Poset A u := ⟨insert n p.stem,p.pool \ Iic n,by
    simpa only [Finset.coe_insert] using (insert_subset (p.subset hn) p.inside),
    diff_subset.trans p.subset,(p.small.union (inIdeal_of_finite _ (finite_Iic n))).mono (by
      intro i hi
      by_cases h : i ∈ Iic n
      · exact Or.inr h
      exact Or.inl ⟨hi.1,fun m => hi.2 ⟨m,h⟩⟩),by
    intro i hi j hj
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact lt_of_not_ge hj.2
    exact p.later i hi j hj.1⟩
  refine ⟨q,⟨Finset.subset_insert _ _,diff_subset,?_⟩,Finset.mem_insert_self _ _⟩
  intro i hi ni
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hn
  exact (ni hi).elim

/-- Boolean membership in the generic set. -/
noncomputable def value (A : Set (Set ℕ)) (u : Set ℕ) (n : ℕ) :
    Completion (Poset A u) :=
  ⨆ p : Poset A u, ⨆ _ : n ∈ p.stem, cone p

theorem decides {p : Poset A u} (h : n ∈ p.stem) : cone p ≤ value A u n :=
  le_iSup_of_le p (le_iSup_of_le h le_rfl)

/-- A condition can put exactly its stem and its pool into the generic set. -/
theorem possible (p : Poset A u) :
    possiblePoints (value A u) (cone p) = (p.stem : Set ℕ) ∪ p.pool := by
  ext i
  change cone p ⊓ value A u i ≠ ⊥ ↔ _
  constructor
  · intro pos
    unfold value at pos
    obtain ⟨q,hq⟩ := positive_inf_join pos
    obtain ⟨hi,h⟩ := positive_inf_join hq
    obtain ⟨r,hp,hr⟩ := cone_compat.mp h
    exact or_iff_not_imp_left.mpr (hp.2.2 _ (hr.1 hi))
  rintro (h | h)
  · exact fun e => cone_pos p (bot_unique ((le_inf le_rfl (decides h)).trans_eq e))
  obtain ⟨q,hq,hi⟩ := take_point h
  exact fun e => cone_pos q (bot_unique ((le_inf (cone_mono hq) (decides hi)).trans_eq e))

theorem supported (hn : n ∉ u) : value A u n = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ le
  have h : n ∈ possiblePoints (value A u) (cone p) := by
    change cone p ⊓ value A u n ≠ ⊥
    exact fun e => cone_pos p (bot_unique ((le_inf le_rfl le).trans_eq e))
  rw [possible] at h
  exact hn (union_subset p.inside p.subset h)

end InfinitaryCombinatorics.Forcing.MadMathias

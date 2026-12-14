import InfinitaryCombinatorics.MAD.RavingPacking
import InfinitaryCombinatorics.Forcing.Closed
import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.IdealNames

/-!
# P-MAD: countable approximations to a generic MAD family

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, §4,
Proposition 34. Work with the reverse inclusion order itself and
the project's Boolean completion. Closure is proved before passing
to the completion. No generic filter is assumed to exist in the
ground universe.
-/

namespace InfinitaryCombinatorics.Forcing.PMad
open Set MADTheory

/-- Countably infinite approximations; each condition has infinitely
many members, each of which is infinite. -/
structure Poset where
  fam : Set (Set ℕ)
  ad : R0.AlmostDisjoint fam
  count : fam.Countable

instance : PartialOrder Poset where
  le p q := q.fam ⊆ p.fam
  le_refl _ := subset_rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm p q h k := by
    cases p; cases q
    congr
    exact Subset.antisymm k h

instance : Nonempty Poset := by
  obtain ⟨_,ha,hc⟩ := countable_seed
  exact ⟨⟨_,ha,hc⟩⟩

theorem extend {p q : Poset} (h : p ≤ q) : q.fam ⊆ p.fam := h

def add (p : Poset) (a : Set ℕ) (h : ADFamily (insert a p.fam)) : Poset :=
  ⟨_,⟨p.ad.1.mono (subset_insert _ _),h⟩,p.count.insert _⟩

theorem add_le (p : Poset) (a : Set ℕ) (h : ADFamily (insert a p.fam)) :
    add p a h ≤ p := subset_insert _ _

theorem closed : CountablyClosed Poset := by
  intro f hf
  have ad : R0.AlmostDisjoint (⋃ i, (f i).fam) := by
    refine ⟨(f 0).ad.1.mono (subset_iUnion _ _),?_,?_⟩
    · intro a ha
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact (f i).ad.2.1 _ hi
    intro a ha b hb ne
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    exact (f (max i j)).ad.2.2 _ (extend (hf (le_max_left _ _)) hi)
      _ (extend (hf (le_max_right _ _)) hj) ne
  exact ⟨⟨_,ad,countable_iUnion (fun i => (f i).count)⟩,fun n => subset_iUnion (fun i => (f i).fam) n⟩

abbrev Algebra := Completion Poset

/-- Membership in the union of the generic approximations. -/
noncomputable def member (a : Set ℕ) : Algebra :=
  ⨆ p : {p : Poset // a ∈ p.fam}, cone p.val

/-- Ground sets small in the generated ideal. -/
noncomputable def small (b : Set ℕ) : Algebra :=
  ⨆ p : {p : Poset // InIdeal p.fam b}, cone p.val

variable {a b : Set ℕ} {p : Poset}

theorem mem_le (h : a ∈ p.fam) : cone p ≤ member a :=
  le_iSup_of_le (⟨p,h⟩ : {p : Poset // a ∈ p.fam}) le_rfl

theorem small_le (h : InIdeal p.fam b) : cone p ≤ small b :=
  le_iSup_of_le (⟨p,h⟩ : {p : Poset // InIdeal p.fam b}) le_rfl

/-- It suffices to refine below each condition forcing the antecedent. -/
theorem refine_le {x y : Algebra} (h : ∀ p : Poset, cone p ≤ x →
    ∃ q ≤ p, cone q ≤ y) : x ≤ y := by
  change x.val ≤ y.val
  intro r hr
  exact cone_le.mp (cone_le_of_dense fun p hp => h p ((cone_mono hp).trans (cone_le.mpr hr)))

theorem realize (h : cone p ≤ member a) : ∃ q ≤ p, a ∈ q.fam := by
  obtain ⟨r,rp,t,ht⟩ := cone_le_iSup_iff.mp h p le_rfl
  have c : Compatible r t.val := cone_compat.mp (fun e =>
    cone_pos r (bot_unique ((le_inf le_rfl ht).trans_eq e)))
  obtain ⟨q,qr,qt⟩ := c
  exact ⟨q,qr.trans rp,extend qt t.property⟩

/-- All members of the finite set are realized together, not on
possibly incompatible refinements. -/
theorem realize_finite {F : Set (Set ℕ)} (fin : F.Finite)
    (h : ∀ a ∈ F, cone p ≤ member a) : ∃ q ≤ p, F ⊆ q.fam := by
  induction F, fin using Set.Finite.induction_on generalizing p with
  | empty => exact ⟨p,le_rfl,empty_subset _⟩
  | @insert a F _ _ ih =>
    obtain ⟨r,rp,hr⟩ := realize (h a (mem_insert _ _))
    obtain ⟨q,qr,hq⟩ := ih fun b hb =>
      (cone_mono rp).trans (h _ (mem_insert_of_mem _ hb))
    exact ⟨q,qr.trans rp,insert_subset (extend qr hr) hq⟩

/-- Exact finite-generator formula including arbitrary finite errors. -/
theorem small_eq (b : Set ℕ) :
    small b = ⨆ F : {F : Set (Set ℕ) // F.Finite ∧ AlmostSubset b (⋃ a ∈ F, a)},
      ⨅ a ∈ F.val, member a := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨p,F,hf,sub,le⟩
    exact le_iSup_of_le ⟨F,hf,le⟩ (le_iInf fun a =>
      le_iInf fun ha => mem_le (sub ha))
  refine iSup_le fun F => refine_le fun p hp => ?_
  obtain ⟨q,qp,sub⟩ := realize_finite F.property.1 fun a ha =>
    hp.trans (iInf₂_le a ha)
  exact ⟨q,qp,small_le ⟨_,F.property.1,sub,F.property.2⟩⟩

/-- Countable closure reads, on one strengthening, all the bits in
any countable table. In particular this handles both reals and
sequences of families of finite sets. -/
theorem read {ι : Type} [Countable ι] [Nonempty ι] (v : ι → Algebra) (p : Poset) :
    ∃ q ≤ p, ∀ i, cone q ≤ v i ∨ cone q ≤ (v i)ᶜ := by
  obtain ⟨e,onto⟩ := exists_surjective_nat ι
  let w (i : ℕ) (b : Bool) : Algebra := if b then v (e i) else (v (e i))ᶜ
  have part : PartitionName w := by
    refine ⟨fun i => ?_,fun i a b ne => ?_⟩
    · rw [iSup_bool_eq]
      exact sup_compl_eq_top
    cases a <;> cases b <;> simp_all only [w, Bool.false_eq_true, ite_false, ite_true,
      compl_inf_eq_bot, inf_compl_eq_bot, ne_eq, not_true_eq_false]
  obtain ⟨q,qp,f,dec⟩ := closed.decides part p
  refine ⟨q,qp,fun i => ?_⟩
  obtain ⟨n,rfl⟩ := onto i
  have h := dec n
  cases he : f n with
  | true => exact Or.inl (by simpa [w, he] using h)
  | false => exact Or.inr (by simpa [w, he] using h)

end InfinitaryCombinatorics.Forcing.PMad

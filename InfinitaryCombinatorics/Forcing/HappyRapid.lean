import InfinitaryCombinatorics.Forcing.HappyWidth
import InfinitaryCombinatorics.Forcing.HappyCriterion
import InfinitaryCombinatorics.Forcing.MadMathiasSplit
import InfinitaryCombinatorics.Forcing.Projection

/-!
# A ground-unsplit dominating real from positive reservoirs

An application of Mathias's happy-family diagonal property and the
ground dense-set test. We work on arbitrary Boolean pieces: a name need
only be generic on the piece in question. In particular any infinite
subname of the positive-reservoir generic yields such a real, not just
the original canonical name.

Compare Chodounský–Guzmán, *Indestructibility of ideals and MAD
families*, Proposition 70. For a Shelah–Steprāns AD family both choices
of reservoir order destroy the family. Only the dual-filter forcing
there has the no-unsplit and no-domination clauses.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal MADTheory

variable {J : SetIdeal ℕ} {B : Type} [CompleteBooleanAlgebra B]
variable {x : ℕ → B}

/-- Lift a hereditary-on-the-reservoir thinning to a dense set of the
restricted conditions, without imposing any conclusion on the stem. -/
theorem generic_thin (hj : J.Admissible) {d : Set ℕ → Prop}
    (h : ∀ u, J.Positive u → ∃ v ⊆ u, J.Positive v ∧ d v)
    {b p : B} (k : ∀ q : Condition J, d q.val.pool →
      p ⊓ inside x q.val.stem q.val.pool ≤ b) :
    p ⊓ genericValue J x ≤ b := by
  let D := {q : Condition J | d q.val.pool}
  have hd : DenseInOrder D := by
    intro q
    obtain ⟨v,s,hv,e⟩ := h _ q.property
    let r : Condition J := ⟨⟨q.val.stem,v,hv.infinite hj,
      fun i hi j hj' => q.val.later i hi j (s hj')⟩,hv⟩
    exact ⟨r,⟨Finset.Subset.refl _,s,fun _ m n => (n m).elim⟩,e⟩
  refine (inf_le_inf_left p (le_genericValue.mp (le_rfl : genericValue J x ≤ _) D hd)).trans ?_
  unfold meets
  rw [inf_iSup₂_eq]
  exact iSup_le fun q => iSup_le (k q)

theorem tail_avoids {s : Finset ℕ} {u a : Set ℕ} (h : Disjoint u a) :
    inside x s u ≤ finiteOn x a := by
  apply le_iSup_of_le (s.sup id + 1)
  refine le_iInf fun n => le_iInf fun l => le_iInf fun m => ?_
  have out : n ∉ s := fun hn => Nat.not_succ_le_self _ (l.trans (Finset.le_sup (f := id) hn))
  exact (le_inside.mp (le_rfl : inside x s u ≤ _)).2 n out
    fun hu => disjoint_left.mp h hu m

/-- Unsplitness only needs a coideal. -/
theorem generic_unsplit (hj : J.Admissible) (a : Set ℕ) :
    genericValue J x ≤ unsplitValue x a := by
  conv_lhs => rw [← top_inf_eq (genericValue J x)]
  apply generic_thin hj (d := fun v => Disjoint v a ∨ Disjoint v aᶜ)
  · intro u hu
    let t : Set ℕ := u
    by_cases m : J.Small (· ∈ ((t ∩ a) : Set ℕ))
    · refine ⟨t \ (t ∩ a),diff_subset,hu.minus m,Or.inl ?_⟩
      exact disjoint_left.mpr fun _ h l => h.2 ⟨h.1,l⟩
    exact ⟨_,inter_subset_left,m,Or.inr (disjoint_left.mpr fun _ h l => l h.2)⟩
  intro q h
  rw [top_inf_eq]
  rcases h with l|r
  · exact le_sup_of_le_left (tail_avoids l)
  exact le_sup_of_le_right (tail_avoids r)

def Gaps (f : ℕ → ℕ) (s : Set ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → ∀ n ≤ i, f n ≤ j

/-- The tail gaps, not the individual values on a predetermined set
of coordinates, are what the happy diagonal controls. -/
theorem gap_thinning (hh : J.Happy) (f : ℕ → ℕ) (u : Set ℕ) (hu : J.Positive u) :
    ∃ v ⊆ u, J.Positive v ∧ Gaps f v := by
  let Q (i : ℕ) := u \ Iio ((Finset.range (i+1)).sup f)
  have dec : Antitone Q := by
    intro i j l n h
    exact ⟨h.1,fun h' => h.2 (show n < (Finset.range (j+1)).sup f from
      lt_of_lt_of_le (show n < (Finset.range (i+1)).sup f from h')
        (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ l))))⟩
  obtain ⟨v,s,hv,h⟩ := (happy_iff_diagonal hh.1).mp hh Q dec
    (fun _ => hu.minus (hh.1.finite_small (finite_Iio _)))
  refine ⟨v,s.trans diff_subset,hv,fun i hi j hj ij n ni => ?_⟩
  exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le ni))).trans
    (le_of_not_gt (h i hi j hj ij).2)

/-- The second endpoint is unconstrained only on the piece where x
is finite. This convention gives a total partition name. -/
noncomputable def second (x : ℕ → B) (n j : ℕ) : B :=
  (infiniteValue x)ᶜ ⊔ ⨆ i ≥ n, ⨆ _ : i < j, x i ⊓ x j

theorem second_total (x : ℕ → B) (n : ℕ) : (⨆ j, second x n j) = ⊤ := by
  apply top_unique
  rw [← show infiniteValue x ⊔ (infiniteValue x)ᶜ = ⊤ from sup_compl_eq_top]
  refine sup_le ?_ (le_iSup_of_le 0 le_sup_left)
  rw [← inf_idem (infiniteValue x)]
  refine (inf_le_inf_right _ (iInf_le _ n)).trans ?_
  rw [iSup₂_inf_eq]
  refine iSup_le fun i => iSup_le fun ni => ?_
  refine (inf_le_inf_left _ (iInf_le _ (i+1))).trans ?_
  rw [inf_iSup₂_eq]
  exact iSup_le fun j => iSup_le fun ij => le_iSup_of_le j
    (le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le ni (le_iSup_of_le ij le_rfl))))

theorem generic_dominates (hh : J.Happy) (x : ℕ → B) :
    ∃ v : ℕ → ℕ → B, PartitionName v ∧
      ∀ f, genericValue J x ≤ leStar (checkName B f) v := by
  choose v l total dis using fun n => refine_cover (second x n) (second_total x n)
  refine ⟨v,⟨total,dis⟩,fun f => ?_⟩
  have infi : genericValue J x ≤ infiniteValue x := generic_infinite hh.1
  refine (le_inf infi le_rfl).trans ?_
  apply generic_thin hh.1 (gap_thinning hh f)
  intro q grow
  let b := inside x q.val.stem q.val.pool
  let k := q.val.stem.sup id + 1
  refine le_iSup_of_le k (le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun j => le_iInf fun bad => ?_)
  by_cases eq : f n = a
  · subst a
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff.mpr
    by_contra nz
    have pos : (infiniteValue x ⊓ b) ⊓ second x n j ≠ ⊥ := fun e =>
      nz (bot_unique ((inf_le_inf_left _ (inf_le_right.trans (l n j))).trans_eq e))
    unfold second at pos
    rw [inf_sup_left,show (infiniteValue x ⊓ b) ⊓ (infiniteValue x)ᶜ = ⊥ from
      bot_unique ((inf_le_inf_right _ inf_le_left).trans inf_compl_eq_bot.le),bot_sup_eq] at pos
    obtain ⟨i,u⟩ := positive_inf_join pos
    obtain ⟨ni,u⟩ := positive_inf_join u
    obtain ⟨ij,u⟩ := positive_inf_join u
    have mem (m) (hm : n ≤ m) (l' : x i ⊓ x j ≤ x m) : m ∈ q.val.pool := by
      by_contra no
      have out : m ∉ q.val.stem := fun e =>
        (Nat.not_succ_le_self _) ((hn.trans hm).trans (Finset.le_sup (f := id) e))
      have s : b ≤ (x m)ᶜ := (le_inside.mp (le_rfl : b ≤ b)).2 m out no
      exact u (bot_unique ((inf_le_inf (inf_le_right.trans s) l').trans compl_inf_eq_bot.le))
    exact bad (grow i (mem i ni inf_le_left) j (mem j (ni.trans ij.le) inf_le_right) ij n ni)
  simp [checkName,eq]

/-- Each infinite thinning has the same unsplitness and computes a
dominating partition name on the given Boolean piece. -/
theorem rapid_subsets (hh : J.Happy) {y : ℕ → B} {b : B}
    (hy : b ≤ genericValue J y) (hi : b ≤ infiniteValue x)
    (hs : b ≤ subsetValue x y) :
    (∀ a : Set ℕ, b ≤ unsplitValue x a) ∧
      ∃ v : ℕ → ℕ → B, PartitionName v ∧ ∀ f, b ≤ leStar (checkName B f) v := by
  have hx := hereditary hh hy hi hs
  obtain ⟨v,hv,dom⟩ := generic_dominates hh x
  exact ⟨fun a => hx.trans (generic_unsplit hh.1 a),v,hv,fun f => hx.trans (dom f)⟩

open Invariants Cardinal

/-- Both orders add an infinite set almost disjoint from A. The
positive side has a dominating real and an unsplit real, while the
dual has neither, even on a nonzero piece. -/
theorem contrast {A : Set (Set ℕ)} (ha : R0.AlmostDisjoint A) (h : SS A) :
    let J := generatedIdeal A
    let g := points J
    (ProperOnClub (Condition J) ∧ ¬ CCC (Condition J)) ∧
    infiniteValue g = ⊤ ∧ (∀ a ∈ A, finiteOn g a = ⊤) ∧
    (∀ s, unsplitValue g s = ⊤) ∧
    (∃ v : ℕ → ℕ → Completion (Condition J), PartitionName v ∧
      ∀ f, leStar (checkName _ f) v = ⊤) ∧
    ChainCondition ℵ₁ (Completion (MadMathias.Poset A univ)) ∧
    MadMathias.NoUnsplit A ∧ MadMathias.NoDominating A ∧
    InfiniteName (MadMathias.value A univ) ∧
    (⨅ a : A, finiteOn (MadMathias.value A univ) a.val) = ⊤ := by
  have hh := generated_happy ha
  obtain ⟨v,hv,dom⟩ := generic_dominates hh (points _)
  obtain ⟨_,ccc,u,d,_,_,inf,m⟩ := MadMathias.shelah_steprans_mathias ha h
  exact ⟨proper_not_ccc ha,points_infinite hh.1,
    (fun _ ma => points_avoid hh.1 (inIdeal_of_mem ma)),
    (fun a => top_unique ((points_generic _).ge.trans (generic_unsplit hh.1 a))),
    ⟨v,hv,fun f => top_unique ((points_generic _).ge.trans (dom f))⟩,ccc,u,d,inf,m⟩

end InfinitaryCombinatorics.Forcing.HappyMathias

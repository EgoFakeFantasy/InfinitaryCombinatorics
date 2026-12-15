import InfinitaryCombinatorics.MAD.StrongTightExtension
import InfinitaryCombinatorics.Filters.Points

/-!
# Strong tightness inside tall P-ideals

Brendle–Guzmán–Hrušák–Raghavan, *Combinatorial properties of MAD
families*, Lemma 49 and Proposition 50, arXiv:2206.14936. Use the old
test-thinning lemma before shrinking individual rows. Shrinking the
original rows arbitrarily need not preserve a strong test.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal Invariants

variable {A : Set (Set ℕ)} {I : SetIdeal ℕ} {X : ℕ → Set ℕ}

/-- A single small set can retain a strong test, after simultaneous
thinning relative to the current AD family. -/
theorem small_strong_test (tall : Tall I) (pi : PIdeal I) (ha : ADFamily A)
    (hx : StrongTest (generatedIdeal A) X) :
    ∃ B : Set ℕ, I.Small (· ∈ B) ∧ StrongTest (generatedIdeal A) (fun n => X n ∩ B) := by
  obtain ⟨Y,sub,thin⟩ := thin_strong_test ha hx
  choose Z hz hi hj using fun n => tall _ (sub n).2
  obtain ⟨B,hB,h⟩ := pi Z hj
  have inf (n : ℕ) : (Y n ∩ B).Infinite := by
    apply ((hi n).diff (h n)).mono
    intro k hk
    exact ⟨hz n hk.1,Classical.byContradiction fun hn => hk.2 ⟨hk.1,hn⟩⟩
  have rows (n : ℕ) : (X n ∩ B).Infinite :=
    (inf n).mono (inter_subset_inter_left _ (sub n).1)
  refine ⟨B,hB,rows,fun b hb => (thin b hb).subset ?_⟩
  intro n hn
  apply ((inf n).diff (show ((X n ∩ B) \ b).Finite from hn)).mono
  intro k hk
  exact ⟨hk.1.1,Classical.byContradiction fun h' => hk.2 ⟨⟨(sub n).1 hk.1.1,hk.1.2⟩,h'⟩⟩

/-- Stronger than the summable, countable-instance row lemma. -/
theorem strong_escape_inside (tall : Tall I) (pi : PIdeal I) (ha : ADFamily A)
    (hc : #A < boundingNumber) (hx : StrongTest (generatedIdeal A) X) :
    ∃ b ⊆ (⋃ n, X n), I.Small (· ∈ b) ∧ b.Infinite ∧ b ∈ Orthogonal A ∧
      ∀ n, (X n ∩ b).Nonempty := by
  obtain ⟨B,hb,hx'⟩ := small_strong_test tall pi ha hx
  obtain ⟨b,sub,inf,o,hit⟩ := strong_escape ha hc hx'
  refine ⟨b,sub.trans (iUnion_mono fun _ => inter_subset_left),
    I.subset_small hb (sub.trans (iUnion_subset fun _ => inter_subset_right)),inf,o,?_⟩
  intro n
  obtain ⟨k,⟨hk,_⟩,hm⟩ := hit n
  exact ⟨k,hk,hm⟩

/-- Every small seed inside the ideal is extended, with actual
members witnessing all tests and completely separable containment. -/
theorem strong_extension_requests {T : Type} (tc : #T ≤ 𝔠)
    (Q : T → Set (Set ℕ) → Prop) (tall : Tall I) (pi : PIdeal I)
    (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠)
    (small : SmallFamily I A)
    (pay : ∀ t : T, ∀ B : Set (Set ℕ), R0.AlmostDisjoint B → SmallFamily I B → #B < 𝔠 →
      ∃ b : Set ℕ, ADFamily (insert b B) ∧ I.Small (· ∈ b) ∧ ∀ D, insert b B ⊆ D → Q t D) :
    ∃ D, A ⊆ D ∧ SmallFamily I D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      StronglyTight (generatedIdeal D) ∧ StrongMembers D ∧ ∀ t, Q t D := by
  have ht : #(ℕ → Set ℕ) ≤ 𝔠 := by
    simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0,le_refl]
  let R := fun (a _ : Set ℕ) => I.Small (· ∈ a)
  have sm {D : Set (Set ℕ)} (inf : D.Infinite) (pairs : D.Pairwise R) : SmallFamily I D := by
    intro a mem
    obtain ⟨b,hb,n⟩ := (inf.diff (finite_singleton a)).nonempty
    exact pairs mem hb (Ne.symm n)
  let P := fun (Y : ℕ → Set ℕ) (B : Set (Set ℕ)) =>
    StrongTest (generatedIdeal B) Y →
      ∃ a ∈ B, a ⊆ (⋃ n, Y n) ∧ ∀ n, (Y n ∩ a).Nonempty
  have step (Y : ℕ → Set ℕ) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hr : B.Pairwise R) (bc : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧ ∀ D, insert b B ⊆ D → P Y D := by
    by_cases hx : StrongTest (generatedIdeal B) Y
    · obtain ⟨b,s,j,inf,o,hit⟩ := strong_escape_inside tall pi hb.2 (bc.trans_eq h.symm) hx
      refine ⟨b,⟨ad_insert_orthogonal hb.2 inf o,?_⟩,fun _ ext _ => ⟨b,ext (mem_insert _ _),s,hit⟩⟩
      rintro a (rfl | mem) _ _ _
      · exact j
      exact sm hb.1 hr a mem
    obtain ⟨a,mem⟩ := hb.1.nonempty
    exact ⟨a,by rw [insert_eq_of_mem mem];exact ⟨hb.2,hr⟩,
      fun _ ext ex => (hx (strong_test_mono ((subset_insert _ _).trans ext) ex)).elim⟩
  have cost : #((ℕ → Set ℕ) ⊕ T) ≤ 𝔠 := by
    rw [mk_sum,lift_id,lift_id]
    exact (add_le_add ht tc).trans_eq (add_eq_self aleph0_le_continuum)
  let P' : ((ℕ → Set ℕ) ⊕ T) → Set (Set ℕ) → Prop := Sum.elim P Q
  have combined (z : (ℕ → Set ℕ) ⊕ T) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B)
      (hr : B.Pairwise R) (bc : #B < 𝔠) :
      ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧ ∀ D, insert b B ⊆ D → P' z D := by
    rcases z with Y|t
    · exact step Y B hb hr bc
    have sb := sm hb.1 hr
    obtain ⟨b,ad,ib,e⟩ := pay t B hb sb bc
    refine ⟨b,⟨ad,?_⟩,e⟩
    rintro a (rfl|m) _ _ _
    · exact ib
    exact sb a m
  obtain ⟨D,sub,hd,pairs,hit⟩ := run_ad_pair cost P' ha hc R (fun a m _ _ _ => small a m) combined
  have strong : StrongMembers D := fun Y => hit (.inl Y)
  have sep := strong.separable hd
  refine ⟨D,sub,sm hd.1 pairs,sep.mad,le_antisymm ?_ ?_,sep,strong.strong,strong,fun t => hit (.inr t)⟩
  · simpa only [mk_set,mk_nat,two_power_aleph0] using mk_set_le D
  exact h.ge.trans (bounding_le_dominating.trans (dominating_le_strong hd strong.strong))

/-- The unadorned extension is the case of no extra requests. -/
theorem strong_extension_inside (tall : Tall I) (pi : PIdeal I)
    (h : boundingNumber = 𝔠) (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠)
    (small : SmallFamily I A) :
    ∃ D, A ⊆ D ∧ SmallFamily I D ∧ MAD D ∧ #D = 𝔠 ∧ CompletelySeparable D ∧
      StronglyTight (generatedIdeal D) ∧ StrongMembers D := by
  obtain ⟨D,s,m,hD,d,sep,st,sm,_⟩ := strong_extension_requests
    (T := Empty) (by simp) (fun _ _ => True) tall pi h ha hc small (fun t => nomatch t)
  exact ⟨D,s,m,hD,d,sep,st,sm⟩

/-- Shrink the members of a countable AD family separately. No
admissibility or properness of the ambient ideal is needed here. -/
theorem seed_inside (tall : Tall I) :
    ∃ D : Set (Set ℕ), R0.AlmostDisjoint D ∧ D.Countable ∧ SmallFamily I D := by
  obtain ⟨A,ha,hc⟩ := countable_seed
  choose f sub inf small using fun a : A => tall a.val (ha.2.1 _ a.property)
  have ad (a b : A) (h : a ≠ b) : (f a ∩ f b).Finite :=
    (ha.2.2 _ a.property _ b.property (mt Subtype.ext h)).subset
      (inter_subset_inter (sub a) (sub b))
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    have q := ad a b ne
    rw [eq,inter_self] at q
    exact inf b q
  letI : Countable A := hc.to_subtype
  letI : Infinite A := ha.1.to_subtype
  refine ⟨range f,⟨infinite_range_of_injective inj,?_,?_⟩,countable_range _,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact inf a
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
    exact ad a b (mt (congrArg f) h)
  · rintro _ ⟨a,rfl⟩
    exact small a

end InfinitaryCombinatorics.MADTheory

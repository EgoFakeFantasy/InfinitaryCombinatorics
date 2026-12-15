import InfinitaryCombinatorics.MAD.MdBookkeeping
import InfinitaryCombinatorics.Forcing.Md

/-!
# A ground provider for the strong Md preservation theorem

Brendle–Cardona–Mejía, Def. 3.13, Lemma 3.14 and Thm. 3.16. For
each response, tag each remainder interval with its left endpoint.
The resulting family of finite sets is positive for the lifted ideal.
Its acceptance arbitrarily far out contradicts that response's test.
There is no need to enumerate all responses, which need not be reals.
-/
namespace InfinitaryCombinatorics.MADTheory.MdSeed
open Set Cardinal Invariants SetIdeal Forcing
variable {A : Set (Set ℕ)}

private def tagged (g : ℕ × Finset A → ℕ) (n : ℕ) (H : Finset A) : Set ℕ :=
  insert n {m | n ≤ m ∧ m < g (n,H) ∧ ∀ a ∈ H, m ∉ a.val}

private def blocks (g : ℕ × Finset A → ℕ) : Set (Set ℕ) :=
  {s | ∃ n H, s = tagged g n H}

private theorem positive (ha : R0.AlmostDisjoint A) (g : ℕ × Finset A → ℕ) :
    FinPositive (generatedIdeal A) (blocks g) := by
  classical
  constructor
  · rintro s ⟨n,H,rfl⟩
    refine ⟨Set.Finite.insert _ ?_,⟨n,mem_insert _ _⟩⟩
    exact (finite_lt_nat (g (n,H))).subset fun _ h => h.2.1
  intro b hb
  change InIdeal A b at hb
  have gap : bᶜ.Infinite := by
    intro h
    apply ideal_proper_of_infinite_ad ha
    simpa only [union_compl_self] using hb.union (inIdeal_of_finite A h)
  obtain ⟨F,hF,sub,left⟩ := hb
  obtain ⟨k,hk⟩ := left.bddAbove
  obtain ⟨n,out,gt⟩ := infinite_tail_point gap (k+1)
  have hf := hF.preimage (Subtype.val_injective (p := (· ∈ A))).injOn
  refine ⟨tagged g n hf.toFinset,⟨n,hf.toFinset,rfl⟩,disjoint_left.mpr ?_⟩
  rintro m (rfl | ⟨lo,_,miss⟩) hm
  · exact out hm
  have outside : m ∉ ⋃ a ∈ F, a := by
    intro h
    obtain ⟨a,h',m'⟩ := mem_iUnion₂.mp h
    exact miss ⟨a,sub h'⟩ (hf.mem_toFinset.mpr h') m'
  exact Nat.not_succ_le_self k ((gt.trans lo).trans (hk ⟨hm,outside⟩))

private theorem obstruct {x : Set ℕ} {g : ℕ × Finset A → ℕ}
    (ok : Accepts x (blocks g)) : ¬ TestRelation (mdTest A) x g := by
  rintro ⟨k,hk⟩
  obtain ⟨s,⟨n,H,rfl⟩,sub,d⟩ := ok k
  have l : k ≤ n := (lt_of_not_ge (fun h : n ≤ k =>
    disjoint_left.mp d (mem_insert _ _) h)).le
  obtain ⟨m,lo,hi,miss,out⟩ := hk (n,H) l
  exact out (sub (Or.inr ⟨lo,hi,miss⟩))

/-- Supply the ground hypothesis, retaining a prescribed small infinite AD seed. -/
theorem extend (pc : 𝔠 ≤ pseudoIntersectionNumber)
    (ha : R0.AlmostDisjoint A) (hc : #A < 𝔠) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = 𝔠 ∧ StrongMd 𝔠 D := by
  obtain ⟨D,sub,ad,sz,tail⟩ := tail_blocks pc ha hc
  have strong : StrongMd 𝔠 D := by
    refine ⟨ad.2.1,sz.ge,fun g => ?_⟩
    have incl : {a : D | TestRelation (mdTest D) a.val g} ⊆
        {a : D | ¬ Accepts a.val (blocks g)} := fun _ t h => obstruct h t
    exact (mk_le_mk_of_subset incl).trans_lt (tail _ (positive ad g))
  exact ⟨D,sub,strong.mad aleph0_lt_continuum ad.2,sz,strong⟩

theorem extend_CH (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ha : R0.AlmostDisjoint A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ #D = ℵ₁ ∧ StrongMd ℵ₁ D := by
  simpa only [ch] using extend (ch.le.trans pseudo_bounds.1) ha
    ((le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum)

end InfinitaryCombinatorics.MADTheory.MdSeed

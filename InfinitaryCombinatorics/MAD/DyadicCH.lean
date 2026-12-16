import InfinitaryCombinatorics.MAD.DyadicPacking
import InfinitaryCombinatorics.MAD.RavingExtension
import InfinitaryCombinatorics.MAD.SSHurewicz
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# A non-Canjar MAD satisfying every countable block test under CH

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Theorem 66(2).
The two lists of tasks are handled by the *same* recursion. The output
also contains any prescribed countably infinite AD seed in the ideal of
density zero. No forcing statement or implication from CH in reverse.
-/

namespace InfinitaryCombinatorics.MADTheory.Dyadic
open Set SetIdeal Cardinal

variable {A : Set (Set ℕ)}

def gather (X : ℕ → ℕ → Set ℕ) (D : Set (Set ℕ)) :=
  (∀ i, BlockSeq (X i)) → (∀ i, FinPositive (generatedIdeal D) (range (X i))) →
    ∃ c, InIdeal D c ∧ ∀ i, {j | X i j ⊆ c}.Infinite

def defeat (Y : ℕ → Set (Set ℕ)) (D : Set (Set ℕ)) :=
  (∀ k, (Y k).Finite ∧ Y k ⊆ full k) → ¬ FinPositive (generatedIdeal D) (⋃ k, Y k)

def ask : ((ℕ → ℕ → Set ℕ) ⊕ (ℕ → Set (Finset ℕ))) → Set (Set ℕ) → Prop :=
  Sum.elim gather (fun Y => defeat (blockRows Y))

/-- Both a finite response and an infinite orthogonal response are usable. -/
theorem answer_task (hs : SmallFamily densityZero A)
    (hc : A.Countable) (t : (ℕ → ℕ → Set ℕ) ⊕ (ℕ → Set (Finset ℕ))) :
    ∃ B : Set ℕ, densityZero.Small (· ∈ B) ∧ B ∈ Orthogonal A ∧
      ∀ D, A ⊆ D → InIdeal D B → ask t D := by
  have null : densityZero.Small (· ∈ (∅ : Set ℕ)) ∧ (∅ : Set ℕ) ∈ Orthogonal A :=
    ⟨densityZero.empty_small,fun _ _ => by simp⟩
  rcases t with X|Y
  · by_cases seq : ∀ i, BlockSeq (X i)
    · by_cases ready : Ready A X
      · obtain ⟨B,s,o,hit⟩ := pack hc seq ready
        exact ⟨B,s,o,fun _ _ sm _ _ => ⟨_,sm,hit⟩⟩
      obtain ⟨i,C,B,t,s,o,bad⟩ := blocker hs hc seq ready
      refine ⟨B,s,o,fun D h sm _ ok => ?_⟩
      obtain ⟨_,⟨j,rfl⟩,dis⟩ := (ok i).2 (C ∪ B) ((ideal_grow h t).union sm)
      exact (bad j dis).elim
    exact ⟨∅,null.1,null.2,fun _ _ _ seq' => (seq seq').elim⟩
  by_cases valid : ∀ k, (blockRows Y k).Finite ∧ blockRows Y k ⊆ full k
  · obtain ⟨B,s,o,hit⟩ := block_selections hs hc valid
    refine ⟨B,s,o,fun D _ sm _ ok => ?_⟩
    obtain ⟨a,t,dis⟩ := ok.2 B sm
    obtain ⟨k,hm⟩ := mem_iUnion.mp t
    obtain ⟨x,hx,p⟩ := hit k a hm
    exact Set.disjoint_left.mp dis hx p
  exact ⟨∅,null.1,null.2,fun _ _ _ v => (valid v).elim⟩

private theorem of_pairs (live : A.Infinite)
    (h : A.Pairwise (fun a _ => densityZero.Small (· ∈ a))) : SmallFamily densityZero A := by
  intro a m
  by_contra e
  exact live ((finite_singleton a).subset fun b u =>
    show b = a from by_contra fun ne => e (h m u (fun g => ne g.symm)))

theorem extend (ch : (𝔠 : Cardinal.{0}) = ℵ₁)
    (ha : R0.AlmostDisjoint A) (hs : SmallFamily densityZero A) (hc : A.Countable) :
    ∃ D, A ⊆ D ∧ MAD D ∧ SmallFamily densityZero D ∧ OmegaBlockSS D ∧
      Tight D ∧ ¬ FinCanjar (generatedIdeal D) ∧ ¬ SS D := by
  let T := (ℕ → ℕ → Set ℕ) ⊕ (ℕ → Set (Finset ℕ))
  let R (a _ : Set ℕ) := densityZero.Small (· ∈ a)
  have ht : #T ≤ 𝔠 := by
    simp only [T,mk_sum,lift_id,mk_arrow,mk_set,mk_finset_of_infinite,mk_nat,
      two_power_aleph0,continuum_power_aleph0]
    exact (Cardinal.add_eq_self aleph0_le_continuum).le
  have step (t : T) (B : Set (Set ℕ)) (hb : R0.AlmostDisjoint B) (pair : B.Pairwise R)
      (len : #B < 𝔠) : ∃ b, (ADFamily (insert b B) ∧ (insert b B).Pairwise R) ∧
        ∀ D, insert b B ⊆ D → ask t D := by
    have count : B.Countable := le_aleph0_iff_set_countable.mp
      (lt_aleph_one_iff.mp (len.trans_eq ch))
    have sm := of_pairs hb.1 pair
    obtain ⟨b,z,o,h⟩ := answer_task sm count t
    rcases b.finite_or_infinite with f | inf
    · obtain ⟨a,ma⟩ := hb.1.nonempty
      refine ⟨a,?_⟩
      rw [insert_eq_of_mem ma]
      exact ⟨⟨hb.2,pair⟩,fun _ sub => h _ sub (inIdeal_of_finite _ f)⟩
    refine ⟨b,⟨ad_insert_orthogonal hb.2 inf o,?_⟩,fun D sub =>
      h D ((subset_insert _ _).trans sub) (inIdeal_of_mem (sub (mem_insert _ _)))⟩
    intro x hx _ _ _
    rcases hx with rfl | hm
    · exact z
    exact sm _ hm
  have small := (le_aleph0_iff_set_countable.mpr hc).trans_lt aleph0_lt_continuum
  obtain ⟨D,sub,had,rel,all⟩ := run_ad_pair ht ask ha small R
    (fun _ m _ _ _ => hs _ m) step
  have hd := of_pairs had.1 rel
  have block : OmegaBlockSS D := fun X => all (.inl X)
  have tight := block.tight had
  have fail : ¬ FinCanjar (generatedIdeal D) := by
    intro ok
    obtain ⟨Y,fin,h⟩ := ok full (positive hd)
    let R' (k : ℕ) := {s : Finset ℕ | (s : Set ℕ) ∈ Y k}
    have eq : blockRows R' = Y := by
      funext k
      refine Subset.antisymm (image_subset_iff.mpr fun _ m => m) fun s m => ?_
      have f := ((positive hd k).1 s ((fin k).2 m)).1
      exact ⟨f.toFinset,show (f.toFinset : Set ℕ) ∈ Y k by rwa [f.coe_toFinset],f.coe_toFinset⟩
    have e : defeat (blockRows R') D := all (.inr R')
    rw [eq] at e
    exact e fin h
  exact ⟨D,sub,tight.weaklyTight.mad,hd,block,tight,fail,fun ss =>
    fail (ss.finHurewicz had.2).canjar⟩

theorem seed : ∃ D, R0.AlmostDisjoint D ∧ SmallFamily densityZero D ∧ D.Countable := by
  obtain ⟨M,_,hm,he⟩ := small_mad_extension (A := ∅) admissible densityZero_tall
    ⟨by simp,by simp⟩ (by simp [SmallFamily])
  let f := hm.1.1.natEmbedding M
  let g n := (f n).val
  have inj : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  have sub : range g ⊆ M := by rintro _ ⟨i,rfl⟩;exact (f i).property
  exact ⟨range g,⟨infinite_range_of_injective inj,ADFamily.mono hm.1.2 sub⟩,
    fun x hx => he x (inIdeal_of_mem (sub hx)),countable_range _⟩

theorem noncanjar_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ D, MAD D ∧ SmallFamily densityZero D ∧ OmegaBlockSS D ∧
      Tight D ∧ ¬ FinCanjar (generatedIdeal D) ∧ ¬ SS D := by
  obtain ⟨A,h,s,c⟩ := seed
  obtain ⟨D,_,p⟩ := extend ch h s c
  exact ⟨D,p⟩

end InfinitaryCombinatorics.MADTheory.Dyadic

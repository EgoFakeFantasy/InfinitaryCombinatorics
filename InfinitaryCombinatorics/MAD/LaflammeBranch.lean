import InfinitaryCombinatorics.MAD.FSigmaDiagonal
import InfinitaryCombinatorics.MAD.BranchFans
import InfinitaryCombinatorics.MAD.Bookkeeping

/-!
# Under CH a Laflamme MAD need not be ⁺-Ramsey

O. Guzmán, *There is a ⁺-Ramsey MAD family*, Proposition 31.  The
diagonal is taken against all Fσ ideals, with a separate test for the
full branch family.  At a nontrivial stage the new positive member
avoids every previous member and every branch, not merely the
countably many coded so far.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Cardinal

namespace BranchFans

variable {A : Set (Set ℕ)} {J : SetIdeal ℕ}

/-- The positive-set choice in Proposition 31. -/
theorem positive_off_branches (hj : Admissible J) (hf : FSigma J)
    (hb : SmallFamily J branches) (ha : A.Countable) (hs : SmallFamily J A) :
    ∃ s : Set ℕ, Positive J s ∧ s ∈ Orthogonal A ∧ s ∈ Orthogonal branches := by
  obtain ⟨s,hp,ho,hd⟩ := hf.decide_avoiding hj.1 (fun i => cone (enc.symm i)) ha hs
  by_cases h : ∃ x, (s ∩ ray x).Infinite
  · obtain ⟨x,hx⟩ := h
    refine ⟨s \ ray x,?_,fun a ha => (ho a ha).subset (inter_subset_inter
      diff_subset Subset.rfl),?_⟩
    · intro ht
      apply hp
      apply J.subset_small (J.union_small ht (hb _ ⟨x,rfl⟩))
      exact fun _ h => or_iff_not_imp_right.mpr fun hn => ⟨h,hn⟩
    · rintro _ ⟨y,rfl⟩
      by_contra hi
      have hy : (s ∩ ray y).Infinite :=
        Infinite.mono (inter_subset_inter diff_subset Subset.rfl) hi
      have e := unique_trace (fun u => by simpa using hd (enc u)) hx hy
      subst y
      exact hi (finite_empty.subset fun _ h => h.1.2 h.2)
  · refine ⟨s,hp,ho,?_⟩
    rintro _ ⟨y,rfl⟩
    exact not_not.mp fun hi => h ⟨y,hi⟩

private def ensure (J : SetIdeal ℕ) (A : Set (Set ℕ)) :=
  Admissible J → SmallFamily J branches → ¬ SmallFamily J A

private theorem step (hf : FSigma J) (hc : A.Countable) :
    (∀ D, A ⊆ D → ensure J D) ∨
      ∃ s ∈ Orthogonal (A ∪ branches), s.Infinite ∧
        ∀ D, insert s A ⊆ D → ensure J D := by
  by_cases done' : ensure J A
  · exact Or.inl (fun _ sub hj hbr hs => done' hj hbr (fun s h => hs _ (sub h)))
  unfold ensure at done'
  push Not at done'
  obtain ⟨hj,hb,hs⟩ := done'
  obtain ⟨s,hpos,ho,ht⟩ := positive_off_branches hj hf hb hc hs
  exact Or.inr ⟨s,fun a h => Or.elim h (ho a) (ht a),
    fun fin => hpos (hj.finite_small fin),fun _ sub _ _ small =>
      hpos (small s (sub (mem_insert _ _)))⟩

end BranchFans

open BranchFans in
/-- A single family satisfying the two conclusions in Proposition 31. -/
theorem BranchFans.laflamme_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ Laflamme A ∧ seed ⊆ A ∧ branches ⊆ A := by
  let T := {J : SetIdeal ℕ | FSigma J}
  letI : Nonempty T := ⟨⟨dyadicWidth,dyadic_fsigma⟩⟩
  obtain ⟨D,hD,hd,hit⟩ := run_ch ch FSigma.card_le
    (fun J : T => ensure J.val) (fun J _ _ hc _ => step J.property hc)
  obtain ⟨M,sub,hm⟩ := exists_mad_extension hd
  have hbr : branches ⊆ M := subset_union_right.trans sub
  have hdm : D ⊆ M := subset_union_left.trans sub
  refine ⟨M,hm,laflamme_iff.mpr ?_,hD.trans hdm,hbr⟩
  intro J hj hf hs
  exact hit ⟨J,hf⟩ hj (fun a h => hs a (hbr h)) fun a h => hs a (hdm h)

theorem laflamme_not_plus_ramsey_ch (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ A : Set (Set ℕ), MAD A ∧ Laflamme A ∧ ¬ PlusRamsey A := by
  obtain ⟨A,hm,h,hs,hb⟩ := BranchFans.laflamme_ch ch
  exact ⟨A,hm,h,BranchFans.not_ramsey hm.1.2 hs hb⟩

end InfinitaryCombinatorics.MADTheory

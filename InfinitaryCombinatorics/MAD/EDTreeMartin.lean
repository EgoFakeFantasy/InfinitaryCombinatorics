import InfinitaryCombinatorics.MAD.EDTree
import InfinitaryCombinatorics.Invariants.Groupwise
import InfinitaryCombinatorics.Invariants.Tower
import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.Forcing.MadMathias
import InfinitaryCombinatorics.Characteristics

/-!
# Fischer–Switzer Theorem 2.4 under the original Martin hypothesis

One direction of the classical connection between 𝔭 and MA(σ-centered)
suffices. Use only the existing Mathias–Příkrý order for the dual of
a generated ideal. No generic extension or converse to Bell's theorem
is needed here.
-/

namespace InfinitaryCombinatorics.MADTheory.EDMartin
open Set Cardinal Invariants Forcing

/-- Directed-set presentation: a stronger condition lies *below* a
weaker one, as in the project's forcing API. Upward closure of the
directed set is unnecessary for meeting dense sets. -/
def SigmaCenteredMA : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], SigmaCentered P →
    ∀ (ι : Type), #ι < 𝔠 → ∀ D : ι → Set P, (∀ i p, ∃ q ≤ p, q ∈ D i) →
      ∃ G : Set P, DirectedOn (· ≥ ·) G ∧ ∀ i, (G ∩ D i).Nonempty

variable {A : Set (Set ℕ)}

private theorem proper_complements (c : R0.Centered A) :
    ¬ InIdeal ((fun a : Set ℕ => aᶜ) '' A) univ := by
  rintro ⟨H,fin,sub,almost⟩
  obtain ⟨S,hs,hf,rfl⟩ := fin.exists_subset_finite_image_eq sub
  have pos : (⋂ a ∈ S, a).Infinite := by
    rcases S.eq_empty_or_nonempty with he | hn
    · rw [he]
      simpa using (infinite_univ : (univ : Set ℕ).Infinite)
    exact c _ hs hf hn
  apply pos
  apply almost.subset
  intro n hn
  refine ⟨mem_univ _,fun h => ?_⟩
  obtain ⟨_,⟨a,ha,rfl⟩,out⟩ := mem_iUnion₂.mp h
  exact out (mem_iInter₂.mp hn a ha)

/-- A small centered family yields a proper dual Mathias order.
Dense stem extensions and dense reservoir restrictions produce a
ground-model pseudointersection from one directed meeting set. -/
theorem pseudo_of_martin (ma : SigmaCenteredMA) (c : R0.Centered A)
    (sm : #A < 𝔠) : ∃ X, PseudoIntersection A X := by
  let I := (fun a : Set ℕ => aᶜ) '' A
  let P := MadMathias.Poset I univ
  let D : ℕ ⊕ A → Set P
    | .inl n => {p | ∃ i ∈ p.stem, n < i}
    | .inr a => {p | p.pool ⊆ a.val}
  have dense : ∀ j p, ∃ q ≤ p, q ∈ D j := by
    rintro (n | a) p
    · have hi : p.pool.Infinite := by
        intro fin
        apply proper_complements c
        apply (p.small.union (inIdeal_of_finite _ fin)).mono
        intro n hn
        by_cases h : n ∈ p.pool
        · exact Or.inr h
        exact Or.inl ⟨hn,h⟩
      obtain ⟨i,hi,lt⟩ := hi.exists_gt n
      obtain ⟨q,le,mem⟩ := MadMathias.take_point hi
      exact ⟨q,le,i,mem,lt⟩
    have s : InIdeal I (univ ∩ a.valᶜ) :=
      (inIdeal_of_mem (mem_image_of_mem (fun a : Set ℕ => aᶜ)
        a.property)).mono inter_subset_right
    obtain ⟨q,le,_,dis⟩ := MadMathias.avoid p s
    exact ⟨q,le,fun n hn => Classical.byContradiction fun out =>
      Set.disjoint_left.mp dis hn out⟩
  have size : #(ℕ ⊕ A) < 𝔠 := by
    simp only [mk_sum,lift_id,mk_nat]
    exact add_lt_of_lt aleph0_lt_continuum.le aleph0_lt_continuum sm
  obtain ⟨G,dir,meet⟩ := ma P (MadMathias.sigmaCentered I univ) _ size D dense
  let X := {n | ∃ p ∈ G, n ∈ p.stem}
  refine ⟨X,?_,?_⟩
  · intro fin
    obtain ⟨N,hN⟩ := fin.bddAbove
    obtain ⟨p,hp,i,hi,lt⟩ := meet (.inl N)
    exact lt.not_ge (hN (show i ∈ X from ⟨p,hp,hi⟩))
  intro a ha
  obtain ⟨p,hp,sub⟩ := meet (.inr ⟨a,ha⟩)
  apply p.stem.finite_toSet.subset
  rintro n ⟨⟨q,hq,hn⟩,out⟩
  obtain ⟨r,_,rp,rq⟩ := dir p hp q hq
  by_contra h
  exact out (sub (rp.2.2 n (rq.1 hn) h))

theorem pseudo_eq_continuum (ma : SigmaCenteredMA) :
    pseudoIntersectionNumber = 𝔠 := by
  refine le_antisymm (pseudo_bounds.2.trans (splittingNumber_le_continuum.trans_eq
    two_power_aleph0)) (le_of_not_gt ?_)
  intro low
  obtain ⟨S,hs,_⟩ := R0.exists_minimal_splitting
  obtain ⟨A,hA,_⟩ := pseudo_of_splitting hs
  obtain ⟨B,ob,sz⟩ := minimumSize_attained (P := PseudoWitness) ⟨A,hA⟩
  exact ob.2 (pseudo_of_martin ma ob.1 (sz.trans_lt low))

end InfinitaryCombinatorics.MADTheory.EDMartin

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants

/-- Fischer–Switzer, Theorem 2.4. The same family can be taken of
size continuum. The proof factors through 𝔭 ≤ 𝔱 ≤ 𝔥 ≤ 𝔟 and uses
the existing strong ED construction, not a forcing extension. -/
theorem tightED_of_martin {F : Set (ℕ → ℕ)}
    (ma : EDMartin.SigmaCenteredMA) (ad : F.Pairwise ED) (small : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ TightED D := by
  have upper := bounding_le_dominating.trans dominating_le_continuum
  have lower := tower_bounds.1.trans (tower_bounds.2.trans distributivity_le_bounding)
  exact tightED_extension (le_antisymm upper
    ((EDMartin.pseudo_eq_continuum ma).symm.le.trans lower)) ad small

theorem tightED_of_ch {F : Set (ℕ → ℕ)}
    (ch : 𝔠 = (ℵ₁ : Cardinal.{0})) (ad : F.Pairwise ED) (small : #F < 𝔠) :
    ∃ D, F ⊆ D ∧ #D = 𝔠 ∧ TightED D := by
  have upper := bounding_le_dominating.trans dominating_le_continuum
  exact tightED_extension (le_antisymm upper
    (ch.le.trans (aleph_one_le_iff.mpr aleph0_lt_boundingNumber))) ad small

end InfinitaryCombinatorics.MADTheory

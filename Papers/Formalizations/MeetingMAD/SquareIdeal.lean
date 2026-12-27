import Formalizations.MeetingMAD.Tagged
import InfinitaryCombinatorics.Filters.Basic
import InfinitaryCombinatorics.Filters.Classes

namespace Formalizations.MeetingMAD

open Set

/-- Finite enumeration of all tuples of a prescribed length with entries in
a finite coordinate pool. -/
def listPower (S : Finset (Finset ℕ)) : ℕ → Finset BoxTuple
  | 0 => {[]}
  | n+1 => S.biUnion (fun X => (listPower S n).image (List.cons X))

theorem mem_listPower {S : Finset (Finset ℕ)} {n : ℕ} {A : BoxTuple} :
    A ∈ listPower S n ↔ A.length = n ∧ ∀ X ∈ A, X ∈ S := by
  classical
  induction n generalizing A with
  | zero => cases A <;> simp [listPower]
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨X,hX,hA⟩ := Finset.mem_biUnion.mp h
      obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hlen,hall⟩ := ih.mp hB
      exact ⟨by simp [hlen],fun Y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hX
        · exact hall Y hy⟩
    · rintro ⟨hlen,hall⟩
      cases A with
      | nil => simp at hlen
      | cons X A =>
        have hX := hall X (by simp)
        have hA : A ∈ listPower S n :=
          ih.mpr ⟨by simpa using hlen,fun Y hy => hall Y (by simp [hy])⟩
        exact Finset.mem_biUnion.mpr ⟨X,hX,Finset.mem_image.mpr ⟨A,hA,rfl⟩⟩

def squareBlock (n : ℕ) : Finset BoxTuple :=
  listPower ((Finset.range (2*n)).powersetCard n) n

theorem squareDomain_eq (n : ℕ) : SquareDomain n = (↑(squareBlock n) : Set BoxTuple) := by
  ext A
  simp only [SquareDomain,Set.mem_setOf_eq,Finset.mem_coe,squareBlock,mem_listPower,
    Finset.mem_powersetCard]
  exact and_congr_right (fun _ => forall₂_congr (fun X _ => and_comm))

theorem squareDomain_finite (n : ℕ) : (SquareDomain n).Finite := by
  rw [squareDomain_eq]
  exact (squareBlock n).finite_toSet

abbrev SquarePoint := Tagged SquareDomain

theorem squareSmall_mono {A B : Bank BoxTuple} (hAB : TailSubset A B) (hB : SquareSmall B) :
    SquareSmall A := by
  obtain ⟨N,hN⟩ := hAB
  obtain ⟨K,M,hM⟩ := hB
  exact ⟨K,max N M,fun n hn k hk h =>
    hM n (by omega) k hk (h.mono (hN n (by omega)))⟩

/-- The actual ordinary set ideal of the diagonal square carrier, linked
to the library's SetIdeal/Katětov infrastructure. -/
def squareIdeal : InfinitaryCombinatorics.SetIdeal SquarePoint where
  Small S := SquareSmall (trace SquareDomain {x | S x})
  empty_small := by
    apply square_single_leaf_small
    exact ⟨0,fun _ _ a _ ha => (ha.1.choose_spec).elim⟩
  subset_small h hsub := squareSmall_mono
    ⟨0,fun n _ => trace_mono (fun _ h => hsub _ h) n⟩ h
  union_small := by
    intro A B h k
    change SquareSmall (trace SquareDomain ({x | A x} ∪ {x | B x}))
    rw [trace_union]
    exact squareSmall_union h k

theorem squareIdeal_proper : squareIdeal.IsProper := by
  intro h
  change SquareSmall (trace SquareDomain Set.univ) at h
  rw [trace_univ] at h
  exact (squarePositive_iff_not_small _).1 square_domain_positive h

theorem squareIdeal_singleton (x : SquarePoint) : squareIdeal.Small (fun p => p = x) := by
  apply square_single_leaf_small
  refine ⟨0,fun n hn a b ha hb => ?_⟩
  obtain ⟨haD,haEq⟩ := ha.1
  obtain ⟨hbD,hbEq⟩ := hb.1
  have he : (⟨(n,a),haD⟩ : SquarePoint) = ⟨(n,b),hbD⟩ := haEq.trans hbEq.symm
  exact congrArg (fun p : SquarePoint => p.val.2) he

/-- Every infinite physical subcarrier has an infinite one-leaf-per-row
subset, hence the square ideal is genuinely tall. -/
theorem squareIdeal_tall : InfinitaryCombinatorics.SetIdeal.Tall squareIdeal := by
  classical
  intro S hS
  have hex (N : ℕ) : ∃ p ∈ S, N ≤ p.val.1 := by
    by_contra! h
    apply hS
    exact (finite_tag_prefix squareDomain_finite N).subset (fun p hp => h p hp)
  choose p hp hpr using hex
  let a : ℕ → SquarePoint := Nat.rec (p 0) (fun _ q => p (q.val.1+1))
  have hstrict : StrictMono (fun j => (a j).val.1) :=
    strictMono_nat_of_lt_succ (fun j => lt_of_lt_of_le (Nat.lt_succ_self _) (hpr _))
  have hinj : Function.Injective a := fun i j h => hstrict.injective (congrArg (fun q => q.val.1) h)
  have ha (j : ℕ) : a j ∈ S := by cases j <;> exact hp _
  let T := Set.range a
  refine ⟨T,fun x hx => by obtain ⟨j,rfl⟩ := hx; exact ha j,
    Set.infinite_range_of_injective hinj,?_⟩
  apply square_single_leaf_small
  refine ⟨0,fun n hn u v hu hv => ?_⟩
  obtain ⟨huD,j,hju⟩ := hu.1
  obtain ⟨hvD,k,hkv⟩ := hv.1
  have hjk : j = k := hstrict.injective ((congrArg (fun x : SquarePoint => x.val.1) hju).trans
    (congrArg (fun x : SquarePoint => x.val.1) hkv).symm)
  subst k
  exact congrArg (fun x : SquarePoint => x.val.2) (hju.symm.trans hkv)

/-- The square CDE on actual tagged sets, suitable for the Katětov
pullback in the later meeting recursion. -/
theorem actual_square_robust_escape (R : Set SquarePoint)
    (hR : ¬squareIdeal.Small (fun x => x ∈ R))
    (F : Set (Set SquarePoint)) (hF : ActualDirected F)
    (hs : ∀ A ∈ F, squareIdeal.Small (fun x => x ∈ A)) :
    ∃ S ⊆ R, ¬squareIdeal.Small (fun x => x ∈ S) ∧ ∀ A ∈ F, (S ∩ A).Finite := by
  have hsmall : ∀ A ∈ trace SquareDomain '' F, SquareSmall A := by
    rintro _ ⟨A,hA,rfl⟩
    exact hs A hA
  obtain ⟨T,hTR,hpos,hdis⟩ := square_robust_directed_escape
    (trace SquareDomain R) ((squarePositive_iff_not_small _).2 hR)
    (trace SquareDomain '' F) (hF.traces squareDomain_finite) hsmall
  let S := assemble SquareDomain T
  have hEq : trace SquareDomain S = T :=
    trace_assemble (fun n => (hTR n).trans inter_subset_right)
  refine ⟨S,?_,?_,?_⟩
  · intro p hp
    exact ((hTR p.val.1 hp).1).choose_spec
  · change ¬ SquareSmall (trace SquareDomain S)
    rw [hEq]
    exact (squarePositive_iff_not_small _).1 hpos
  · intro A hA
    apply (tailDisjoint_trace_iff squareDomain_finite S A).1
    rw [hEq]
    exact hdis (trace SquareDomain A) ⟨A,hA,rfl⟩

end Formalizations.MeetingMAD
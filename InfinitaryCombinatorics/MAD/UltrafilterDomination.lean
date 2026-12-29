import InfinitaryCombinatorics.MAD.FiniteDomination
import InfinitaryCombinatorics.Invariants.Relational

/-!
# Covering by bounds modulo free ultrafilters

A response to a function consists of a free ultrafilter and an upper
bound modulo that ultrafilter. Both may vary with the response. When
fewer than cov(𝒟_fin) distinct ultrafilters occur, one of their fibers
must already dominate every function.
-/

namespace InfinitaryCombinatorics.Invariants
open Set Filter Cardinal

/-- The ultrafilter is part of the response. -/
def ultraBound (f : ℕ → ℕ) (b : FreeUltra × (ℕ → ℕ)) : Prop :=
  f ≤ᶠ[(b.1.val : Filter ℕ)] b.2

variable {ι : Type}

/-- Simultaneous strict bounds even when the filters in the tests vary. -/
theorem ultra_diagonal_of_lt_covDfin (q : ι → FreeUltra) (g : ι → ℕ → ℕ)
    (size : #ι < covDfin) :
    ∃ f : ℕ → ℕ, ∀ i, {n | g i n < f n} ∈ (q i).val := by
  let D (i : ι) := {f : ℕ → ℕ | f ≤ᶠ[((q i).val : Filter ℕ)] g i}
  have non (i : ι) : ¬ FinitelyDominating (D i) := by
    refine not_finitelyDominating_iff.mpr ⟨q i,fun n => g i n + 1,fun f hf => ?_⟩
    exact (show ∀ᶠ n in ((q i).val : Filter ℕ), f n ≤ g i n from hf).mono
      fun _ le => Nat.lt_succ_of_le le
  obtain ⟨f,out⟩ := avoid_of_lt_covDfin D non size
  refine ⟨f,fun i => ?_⟩
  have h : ∀ᶠ n in ((q i).val : Filter ℕ), ¬ f n ≤ g i n :=
    Ultrafilter.compl_mem_iff_notMem.mpr (out i)
  exact h.mono fun _ hn => lt_of_not_ge hn

theorem covDfin_le_of_ultraCover (q : ι → FreeUltra) (g : ι → ℕ → ℕ)
    (cover : ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[((q i).val : Filter ℕ)] g i) :
    covDfin ≤ #ι := by
  refine le_of_not_gt fun small => ?_
  obtain ⟨f,diag⟩ := ultra_diagonal_of_lt_covDfin q g small
  obtain ⟨i,hit⟩ := cover f
  have lt : ∀ᶠ n in ((q i).val : Filter ℕ), g i n < f n := diag i
  obtain ⟨n,hn,le⟩ := (lt.and hit).exists
  exact hn.not_ge le

/-- Exact minimum, allowing repeated functions and repeated ultrafilters. -/
theorem covDfin_isLeast_ultraCover :
    IsLeast {κ : Cardinal.{0} | ∃ (I : Type) (q : I → FreeUltra) (g : I → ℕ → ℕ),
      #I = κ ∧ ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[((q i).val : Filter ℕ)] g i} covDfin := by
  constructor
  · obtain ⟨S,⟨non,cover⟩,card⟩ := exists_minimum_dfinCover
    choose q g bound using fun D : S => not_finitelyDominating_iff.mp (non _ D.property)
    refine ⟨S,q,g,card,fun f => ?_⟩
    obtain ⟨D,hd,hf⟩ := mem_sUnion.mp (show f ∈ ⋃₀ S by rw [cover]; exact mem_univ _)
    let i : S := ⟨D,hd⟩
    have lt : ∀ᶠ n in ((q i).val : Filter ℕ), f n < g i n := bound i f hf
    exact ⟨i,lt.mono fun _ h => h.le⟩
  rintro κ ⟨I,q,g,eq,h⟩
  exact (covDfin_le_of_ultraCover q g h).trans_eq eq

/-- The same invariant as the dominating number of the relational system
of ultrafilter/function pairs. -/
theorem covDfin_eq_dominating_ultraBound :
    covDfin = Relational.dominating ultraBound := by
  obtain ⟨I,q,g,card,cover⟩ := covDfin_isLeast_ultraCover.1
  let pair (i : I) := (q i,g i)
  have dom : Relational.Dominates ultraBound (range pair) := by
    intro f
    obtain ⟨i,hit⟩ := cover f
    exact ⟨pair i,mem_range_self i,hit⟩
  refine le_antisymm ?_ ((minimumSize_le dom).trans (mk_range_le.trans_eq card))
  obtain ⟨D,hd,eq⟩ := minimumSize_attained (P := Relational.Dominates ultraBound) ⟨_,dom⟩
  refine (covDfin_le_of_ultraCover (fun i : D => i.val.1) (fun i => i.val.2) ?_).trans_eq eq
  intro f
  obtain ⟨b,hb,hit⟩ := hd f
  exact ⟨⟨b,hb⟩,hit⟩

/-- If the number of distinct ultrafilters is small, one fiber alone
covers Baire space. There is no size bound on the index type. -/
theorem ultraCover_dominating_fiber (q : ι → FreeUltra) (g : ι → ℕ → ℕ)
    (cover : ∀ f : ℕ → ℕ, ∃ i, f ≤ᶠ[((q i).val : Filter ℕ)] g i)
    (few : #(range q) < covDfin) :
    ∃ p ∈ range q, ∀ f : ℕ → ℕ, ∃ i, q i = p ∧ f ≤ᶠ[(p.val : Filter ℕ)] g i := by
  by_contra fail
  have miss (p : range q) : ∃ f : ℕ → ℕ, ∀ i, q i = p.val →
      ¬ f ≤ᶠ[(p.val.val : Filter ℕ)] g i := by
    have out : ¬ ∀ f : ℕ → ℕ, ∃ i, q i = p.val ∧ f ≤ᶠ[(p.val.val : Filter ℕ)] g i :=
      fun h => fail ⟨p.val,p.property,h⟩
    obtain ⟨f,hf⟩ := not_forall.mp out
    exact ⟨f,fun i hi le => hf ⟨i,hi,le⟩⟩
  choose h hh using miss
  apply few.not_ge
  refine covDfin_le_of_ultraCover (fun p : range q => p.val) h fun f => ?_
  obtain ⟨i,hit⟩ := cover f
  let p : range q := ⟨q i,mem_range_self i⟩
  have out : ∀ᶠ n in ((q i).val : Filter ℕ), ¬ h p n ≤ g i n :=
    Ultrafilter.compl_mem_iff_notMem.mpr (hh p i rfl)
  have good : ∀ᶠ n in ((q i).val : Filter ℕ), f n ≤ g i n := hit
  exact ⟨p,(good.and out).mono fun _ a => a.1.trans (lt_of_not_ge a.2).le⟩

end InfinitaryCombinatorics.Invariants

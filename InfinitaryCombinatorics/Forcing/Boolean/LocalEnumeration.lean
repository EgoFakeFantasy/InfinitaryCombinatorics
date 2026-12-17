import InfinitaryCombinatorics.Forcing.Boolean.Enumeration

/-! Read a local bijection as a list of distinct names. Off its Boolean
region the list may be filled by any prescribed family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

namespace Point
variable (U : Point B) {J : Type}

theorem infinite_index (g : J → Name B)
    (h : U.model.CardinalLessOrEqual U.pairs (U.proj naturals) (U.proj (family g))) :
    Infinite J := by
  classical
  by_contra! fin
  let := Fintype.ofFinite J
  have pick (b : J → B) (s : Finset J) :
      U.holds (⨆ j ∈ s, b j) → ∃ j, U.holds (b j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.iSup_insert,U.sup]
      exact fun h => h.elim (fun ha => ⟨a,ha⟩) ih
  obtain ⟨t,ht⟩ := U.small_cover _ g h
  have image (n : ℕ) : ∃ j, U.proj (num n) = U.proj (t j) := by
    have hn := ht _ (U.num_mem n)
    rw [U.mem,mem_family] at hn
    obtain ⟨j,hj⟩ := pick (fun j => Name.eqv (num n) (t j)) Finset.univ (by simpa using hn)
    exact ⟨j,(U.eq _ _).mpr hj⟩
  choose f hf using image
  have inj : Function.Injective f := by
    intro i j e
    apply U.num_injective
    exact (hf i).trans (by rw [e]; exact (hf j).symm)
  exact (not_finite_iff_infinite.mpr (Infinite.of_injective f inj)) fin

end Point

theorem local_enum {J : Type} (g d : J → Name B) (A f : Name B) (p : B)
    (valid : ∀ V : Point B, V.holds p → V.model.IsSetBijectionFromTo V.pairs
      (V.proj f) (V.proj (family g)) (V.proj A)) :
    ∃ t : J → Name B, (∀ (V : Point B), V.holds p →
      ∀ j, V.model.PairMember V.pairs (V.proj (g j)) (V.proj (t j)) (V.proj f)) ∧
      ∀ (V : Point B), ¬ V.holds p → ∀ j, V.proj (t j) = V.proj (d j) := by
  have img (j : J) := maximum (fun y => entry (g j) y f)
    (Reads.respects (R := fun V y => V.model.PairMember V.pairs (V.proj (g j)) y (V.proj f))
      (p := fun y => entry (g j) y f) (fun y => entry_reads _ y _))
  choose s hs using img
  let w := fun i : Bool => if i then p else pᶜ
  have dis : ∀ i j, i ≠ j → w i ⊓ w j = ⊥ := by
    intro i j ne
    cases i <;> cases j <;> simp_all [w]
  let x j := fun i : Bool => if i then s j else d j
  refine ⟨fun j => Name.mix (x j) w,?_,?_⟩
  · intro V hp j
    have e : V.proj (s j) = V.proj (Name.mix (x j) w) :=
      (V.eq _ _).mpr (V.mono hp (Name.mix_eq (x j) w dis true))
    rw [← e]
    obtain ⟨a,_,ha⟩ := (valid V hp).1.1.2.2 _ (V.in_family g j)
    obtain ⟨y,rfl⟩ := V.onto a
    apply (entry_reads _ _ _ V).mp
    exact V.mono ((entry_reads _ _ _ V).mpr ha)
      ((le_iSup (fun z => entry (g j) z f) y).trans_eq (hs j).symm)
  · intro V hp j
    exact ((V.eq _ _).mpr (V.mono ((V.compl _).mpr hp) (Name.mix_eq (x j) w dis false))).symm

end InfinitaryCombinatorics.Forcing.Boolean

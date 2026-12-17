import InfinitaryCombinatorics.Forcing.Boolean.FiniteReading

/-! Finite internal subsets are mixtures of finite sublists. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

namespace Point
variable (U : Point B) {I : Type}

theorem finite_size (g : I → Name B) (s : Finset I) {k : ℕ} (size : s.card ≤ k) :
    U.model.CardinalLessOrEqual U.pairs (U.proj (family fun j : s => g j))
      (U.proj (num k)) := by
  have zf := ZFC.models_zf_l U.models_zfc
  rw [U.num_as_family]
  apply U.family_le_ordinal
  · rw [← U.num_as_family]
    exact (U.omega_name.isOrdinal (ZF.modelsKP zf)).mem (U.num_mem k)
  · exact fun V i j e => Fin.ext (V.num_injective e)
  · simpa [Cardinal.mk_fintype] using size

theorem finite_cover (g : I → Name B) (a : Name B) {k : ℕ}
    (sub : U.model.MemberSubset (U.proj a) (U.proj (family g)))
    (size : U.model.CardinalLessOrEqual U.pairs (U.proj a) (U.proj (num k))) :
    U.holds (⨆ s : {s : Finset I // s.card ≤ k}, Name.eqv a (family fun j : s.val => g j)) := by
  classical
  rw [U.num_as_family] at size
  obtain ⟨t,cover⟩ := U.small_cover _ _ size
  let q (j : Fin k) (i : Option I) :=
    i.elim (Name.mem (t j) a)ᶜ (fun l => Name.mem (t j) a ⊓ Name.eqv (t j) (g l))
  have possible (j : Fin k) : U.holds (⨆ i, q j i) := by
    by_cases h : U.model.mem (U.proj (t j)) (U.proj a)
    · have hg := sub _ h
      rw [U.mem,mem_family] at hg
      exact U.mono ((U.inf _ _).mpr ⟨(U.mem _ _).mp h,hg⟩) (by
        rw [inf_iSup_eq]
        exact iSup_le fun i => le_iSup (q j) (some i))
    · exact U.mono ((U.compl _).mpr (mt (U.mem _ _).mpr h)) (le_iSup (q j) none)
  let c := ⨅ x, Name.mem x a ⇨ Name.mem x (family t)
  have hc : U.holds c := (U.subset _ _).mp cover
  apply U.mono ((U.inf _ _).mpr ⟨hc,U.finite_choice q possible⟩)
  rw [inf_iSup_eq]
  refine iSup_le fun f => ?_
  let s := (Finset.univ.image f).eraseNone
  have small : s.card ≤ k := by
    unfold s
    rw [Finset.card_eraseNone_eq_card_erase]
    exact Finset.card_erase_le.trans (Finset.card_image_le.trans (by simp))
  refine le_iSup_of_le (⟨s,small⟩ : {s : Finset I // s.card ≤ k}) (le_of_points fun V hv => ?_)
  rw [V.inf,V.finite_meet] at hv
  have cond := (V.subset _ _).mpr hv.1
  apply (V.eq _ _).mp
  apply V.extensional.eq_of_same_members
  intro x
  rw [V.finite_mem]
  constructor
  · intro hx
    obtain ⟨j,rfl⟩ := (V.finite_mem t _).mp (cond _ hx)
    have hj := hv.2 j
    cases e : f j with
    | none =>
      rw [e] at hj
      exact ((V.compl _).mp hj ((V.mem _ _).mp hx)).elim
    | some i =>
      have hi : i ∈ s := Finset.mem_eraseNone.mpr (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
      rw [e] at hj
      exact ⟨⟨i,hi⟩,(V.eq _ _).mpr ((V.inf _ _).mp hj).2⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp (show i.val ∈ s from i.property))
    have hj := hv.2 j
    rw [e] at hj
    have pair : V.holds (Name.mem (t j) a ⊓ Name.eqv (t j) (g i.val)) := hj
    rw [V.inf,← V.mem,← V.eq] at pair
    exact pair.2 ▸ pair.1

end Point
end InfinitaryCombinatorics.Forcing.Boolean

import Formalizations.MeetingMADNegative.RelativeFiniteLaverInterface
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-!
# Native ordinary Laver property suffices for fixed ground alphabets

Finite alphabets are enumerated once in the ground. The native
width-specific Laver theorem for bounded natural names supplies the
correct actual finite-set menu, with no relative-tail factor assumed.
-/
namespace Formalizations.MeetingMADNegative
open InfinitaryCombinatorics.Forcing
open scoped ENNReal BigOperators InfinitaryCombinatorics.Forcing

theorem groundFiniteLaver_of_laverAt {C : Type} [CompleteBooleanAlgebra C]
    {h : ℕ → ℕ} (hL : LaverAt C h) : GroundFiniteLaverAt (C := C) h := by
  classical
  intro A _ _ v hv d hd
  let e (n : ℕ) := Fintype.equivFin (A n)
  let code (n : ℕ) (a : A n) : ℕ := (e n a).val
  have hcode (n : ℕ) : Function.Injective (code n) :=
    Fin.val_injective.comp (e n).injective
  let name (n j : ℕ) : C :=
    if hj : j<Fintype.card (A n) then v n ((e n).symm ⟨j,hj⟩) else ⊥
  have hread (n : ℕ) (a : A n) : name n (code n a)=v n a := by
    simp [name,code,(e n a).isLt]
  have hpart : PartitionName name := by
    constructor
    · intro n
      apply top_unique
      rw [← hv.1 n]
      exact iSup_le (fun a => le_iSup_of_le (code n a) (hread n a).ge)
    · intro n a b hab
      by_cases ha : a<Fintype.card (A n) <;> by_cases hb : b<Fintype.card (A n)
      · simp only [name,dite_eq_left ha,dite_eq_left hb]
        exact hv.2 n _ _ (fun h => hab (congrArg Fin.val ((e n).symm.injective h)))
      · simp [name,hb]
      · simp [name,ha]
      · simp [name,ha]
  have hbounded (n : ℕ) : d ≤ belowAt name n (Fintype.card (A n)) := by
    apply le_trans le_top
    rw [← hv.1 n]
    apply iSup_le
    intro a
    exact le_iSup_of_le (code n a) (le_iSup_of_le (e n a).isLt.le (hread n a).ge)
  obtain ⟨q,hq,hnq,S,hS⟩ := hL name hpart d hd (fun n => Fintype.card (A n)) hbounded
  let F (n : ℕ) : Finset (A n) := Finset.univ.filter (fun a => code n a ∈ S.val n)
  have hF (n : ℕ) : (F n).card≤h n := by
    rw [← Finset.card_image_of_injective (F n) (hcode n)]
    apply le_trans _ (S.property n)
    apply Finset.card_le_card
    rintro j hj
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hj
    exact (Finset.mem_filter.mp ha).2
  refine ⟨q,hq,hnq,(fun n => ⟨F n,hF n⟩),0,?_⟩
  intro n _ a ha
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra hn
  have hmem : code n a ∈ S.val n := event_of_compatible hpart
    (by rwa [hread]) (hS n)
  exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hmem⟩)

theorem relativeFiniteLaver_of_laverAt {B C : Type}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (e : CompleteLatticeHom B C) {h : ℕ → ℕ} (hL : LaverAt C h) :
    RelativeFiniteLaverAt e h :=
  relativeFiniteLaver_of_ground e (groundFiniteLaver_of_laverAt hL)

#print axioms groundFiniteLaver_of_laverAt
#print axioms relativeFiniteLaver_of_laverAt
end Formalizations.MeetingMADNegative

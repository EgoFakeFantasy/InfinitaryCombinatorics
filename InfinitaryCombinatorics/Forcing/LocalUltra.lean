import InfinitaryCombinatorics.Forcing.SubsetSchedule
import InfinitaryCombinatorics.Forcing.UltraValues

/-! Thin a Boolean ultrafilter base by taking local representatives
inside the base. Restore directedness by closing under finite meets. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}} {F : Set (ℕ → B)}

theorem UltraBase.thin (h : UltraBase F) (inf : ℵ₀ ≤ κ)
    (schedule : SubsetSchedule (· ∈ F) κ) :
    ∃ G : Set (ℕ → B), #G ≤ κ ∧ UltraBase G := by
  classical
  obtain ⟨f,valid,read⟩ := schedule
  let I := κ.ord.ToType
  have size : #I = κ := mk_ord_toType _
  haveI : Infinite I := aleph0_le_mk_iff.mp (inf.trans_eq size.symm)
  let m (t : Finset I) := ⨅ i ∈ t, f i
  have below (t : Finset I) : ∃ a ∈ F, a ≤ m t := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := h.1.1
      exact ⟨a,ha,by simp [m]⟩
    | @insert i t _ ih =>
      obtain ⟨a,ha,l⟩ := ih
      obtain ⟨w,hw,u,v⟩ := h.1.2.2 _ (valid i) a ha
      refine ⟨w,hw,le_iInf fun j => le_iInf fun hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact u
      exact (v.trans l).trans (iInf_le_of_le j (iInf_le _ hj))
  refine ⟨range m,mk_range_le.trans_eq (by rw [mk_finset_of_infinite,size]),
    ⟨range_nonempty _,?_,?_⟩,?_⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨a,ha,l⟩ := below t
    exact infiniteValue_iff.mp (top_unique ((infiniteValue_iff.mpr (h.1.2.1 a ha)).ge.trans
      (infiniteValue_mono l)))
  · rintro _ ⟨t,rfl⟩ _ ⟨u,rfl⟩
    exact ⟨_,mem_range_self (t ∪ u),
      le_iInf fun j => le_iInf fun hj => iInf_le_of_le j
        (iInf_le _ (Finset.mem_union_left u hj)),
      le_iInf fun j => le_iInf fun hj => iInf_le_of_le j
        (iInf_le _ (Finset.mem_union_right t hj))⟩
  intro s
  let D (v : ℕ → B) := subsetValue v s ⊔ subsetValue v sᶜ
  let b := ⨆ a ∈ range m, D a
  have l (a) (ha : a ∈ F) : D a ≤ b := by
    rw [← compl_compl b,le_compl_iff_disjoint_right,disjoint_iff]
    by_contra bad
    obtain ⟨q,le,nz,i,eq⟩ := read a ha _ bad
    have transfer (x : ℕ → B) : AgreeOn q (subsetValue a x) (subsetValue (f i) x) :=
      AgreeOn.meet fun n => ((eq n).inf (AgreeOn.refl q (x n)ᶜ)).compl
    have mem : f i ∈ range m := ⟨{i},by simp [m]⟩
    have cmp : q ≤ D (f i) := by
      have hq : q ≤ D a := le.trans inf_le_left
      rw [← inf_eq_left.mpr hq]
      unfold D
      rw [inf_sup_left]
      unfold AgreeOn at transfer
      exact sup_le ((transfer s).le.trans (inf_le_right.trans le_sup_left))
        ((transfer sᶜ).le.trans (inf_le_right.trans le_sup_right))
    have qb : q ≤ b := cmp.trans (le_iSup_of_le _ (le_iSup_of_le mem le_rfl))
    exact nz (bot_unique ((le_inf qb (le.trans inf_le_right)).trans inf_compl_eq_bot.le))
  exact top_unique ((h.2 s).ge.trans (iSup_le fun a => iSup_le (l a)))

end InfinitaryCombinatorics.Forcing

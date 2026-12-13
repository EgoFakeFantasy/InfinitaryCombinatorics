import InfinitaryCombinatorics.Forcing.Counting
import InfinitaryCombinatorics.Forcing.Bounding
import InfinitaryCombinatorics.Forcing.TailValue

/-! A ccc forcing of size at most the ground continuum preserves its
size. Under ground CH both bounds in the Baire system are then ℵ₁. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

variable {B P : Type} [CompleteBooleanAlgebra B] [Preorder P]

theorem strict_excludes_reverse {v w : ℕ → ℕ → B}
    (hv : PartitionName v) (hw : PartitionName w) :
    tailValue (fun _ => (· < ·)) v w ⊓ leStar w v = ⊥ := by
  by_contra pos
  unfold leStar at pos
  rw [inf_iSup_eq] at pos
  obtain ⟨k,hk⟩ := positive_join pos
  unfold tailValue at hk
  rw [iSup_inf_eq] at hk
  obtain ⟨l,hl⟩ := positive_join hk
  let n := max k l
  obtain ⟨a,ha⟩ := hv.possible hl n
  obtain ⟨b,hb⟩ := hw.possible ha n
  have lt : a < b := relationValue.decide (R := (· < ·)) (v := v n) (w := w n) hb
    (inf_le_left.trans inf_le_right) inf_le_right
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
      ((iInf_le _ n).trans (iInf_le _ (le_max_right _ _))))))
  exact lt.not_ge (relationValue.decide (R := (· ≤ ·)) (v := w n) (w := v n) hb
    inf_le_right (inf_le_left.trans inf_le_right)
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans
      ((iInf_le _ n).trans (iInf_le _ (le_max_left _ _)))))))

theorem small_not_dominating {J : Type} (small : #J < ℵ₁) (v : J → ℕ → ℕ → B)
    (hv : ∀ i, PartitionName (v i)) :
    ∃ w, PartitionName w ∧ ∀ i, leStar w (v i) = ⊥ := by
  have fit : Fits (fun _ (a b : ℕ) => a < b) id := by
    intro _ F _
    exact ⟨F.sup id + 1,fun _ ha => Nat.lt_succ_of_le (Finset.le_sup (f := id) ha)⟩
  obtain ⟨w,hw,h⟩ := fit.small (fun i => ⟨i+1,fun _ hi => hi⟩) small v hv
  refine ⟨w,hw,fun i => ?_⟩
  have e := strict_excludes_reverse (hv i) hw
  rw [h i,top_inf_eq] at e
  exact e

theorem CCC.baire_size (cc : CCC P) (small : #P ≤ 𝔠) :
    #(ℕ → ℕ → Completion P) ≤ 𝔠 := by
  have bound : #P + 1 ≤ 𝔠 :=
    (add_le_add small one_le_aleph0).trans_eq continuum_add_aleph0
  exact count_sequences (count_sequences (cc.size.trans
    ((power_le_power_right bound).trans_eq continuum_power_aleph0)) continuum_power_aleph0)
    continuum_power_aleph0

theorem CCC.continuum [Nonempty P] (cc : CCC P) (small : #P ≤ 𝔠) :
    (∀ x y : ℕ → ℕ, x ≠ y →
      (⨅ n, relationValue (· = ·) (checkName (Completion P) x n)
        (checkName (Completion P) y n)) = ⊥) ∧
      #{v : ℕ → ℕ → Completion P | PartitionName v} ≤ 𝔠 := by
  refine ⟨fun x y ne => ?_,(mk_set_le _).trans (cc.baire_size small)⟩
  by_contra pos
  exact ne (funext fun n => relationValue.decide (R := (· = ·))
    (v := checkName (Completion P) x n) (w := checkName (Completion P) y n)
    pos (by simp [checkName]) (by simp [checkName]) (iInf_le _ n))

theorem CCC.ch_values (cc : CCC P) (small : #P ≤ 𝔠) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Completion P)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Completion P)) ℵ₁ := by
  have size : #{v : ℕ → ℕ → Completion P | PartitionName v} ≤ ℵ₁ :=
    (mk_set_le _).trans ((cc.baire_size small).trans_eq ch)
  refine ⟨⟨⟨_,size,fun _ h => h,?_⟩,fun _ s => small_bounded s⟩,
    ⟨⟨_,size,fun _ h => h,fun v hv => top_unique
      (le_iSup_of_le v (le_iSup_of_le hv (leStar_self hv).ge))⟩,
      fun _ s => small_not_dominating s⟩⟩
  intro v hv
  obtain ⟨w,hw,miss⟩ := small_not_dominating (mk_nat.trans_lt aleph0_lt_aleph_one)
    (fun _ => v) (fun _ => hv)
  exact bot_unique ((iInf_le_of_le w (iInf_le _ hw)).trans_eq (miss 0))


end InfinitaryCombinatorics.Forcing

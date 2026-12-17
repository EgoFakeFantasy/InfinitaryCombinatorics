import InfinitaryCombinatorics.Forcing.Boolean.Cardinals

/-! A small local cover of Baire names bounds the entire internal power
set. This also works when the completion itself is too large to count. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

def BaireCover (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal) :=
  ∃ F : Set (ℕ → ℕ → B), #F ≤ κ ∧ (∀ y ∈ F, PartitionName y) ∧
    ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤

def binaryRows (v : ℕ → B) (n a : ℕ) : B :=
  if a = 0 then v n else if a = 1 then (v n)ᶜ else ⊥

theorem binary_partition (v : ℕ → B) : PartitionName (binaryRows v) := by
  constructor
  · intro n
    apply top_unique
    rw [← sup_compl_eq_top (x := v n)]
    exact sup_le (le_iSup_of_le 0 (by simp [binaryRows])) (le_iSup_of_le 1 (by simp [binaryRows]))
  · intro n a b ne
    by_cases ha : a = 0
    · by_cases hb : b = 1
      · simp [ha,hb,binaryRows]
      · simp [binaryRows,hb,show b ≠ 0 from ha ▸ Ne.symm ne]
    · by_cases h : a = 1
      · by_cases hb : b = 0
        · simp [binaryRows,h,hb]
        · simp [binaryRows,hb,show b ≠ 1 from h ▸ Ne.symm ne]
      · simp [binaryRows,ha,h]

theorem same_column {x y : ℕ → ℕ → B} (hx : PartitionName x) (hy : PartitionName y)
    (n a : ℕ) :
    relationValue (· = ·) (x n) (y n) ⊓ x n a = relationValue (· = ·) (x n) (y n) ⊓ y n a := by
  let b := relationValue (· = ·) (x n) (y n)
  apply le_antisymm
  · refine le_inf inf_le_left ?_
    calc
      b ⊓ x n a = (b ⊓ x n a) ⊓ ⨆ j, y n j := by rw [hy.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun j => ?_
        by_cases h : b ⊓ x n a ⊓ y n j = ⊥
        · exact h.le.trans bot_le
        have e : a = j := relationValue.decide (R := (· = ·)) (v := x n) (w := y n) h (inf_le_left.trans inf_le_right) inf_le_right
          (inf_le_left.trans inf_le_left)
        subst j
        exact inf_le_right
  · refine le_inf inf_le_left ?_
    calc
      b ⊓ y n a = (b ⊓ y n a) ⊓ ⨆ j, x n j := by rw [hx.1,inf_top_eq]
      _ ≤ _ := by
        rw [inf_iSup_eq]
        refine iSup_le fun j => ?_
        by_cases h : b ⊓ y n a ⊓ x n j = ⊥
        · exact h.le.trans bot_le
        have e : j = a := relationValue.decide (R := (· = ·)) (v := x n) (w := y n) h inf_le_right (inf_le_left.trans inf_le_right)
          (inf_le_left.trans inf_le_left)
        subst j
        exact inf_le_right

theorem read_binary (v : ℕ → B) {y : ℕ → ℕ → B} (hy : PartitionName y) :
    (⨅ n, relationValue (· = ·) (binaryRows v n) (y n)) ≤
      Name.eqv (real v) (real fun n => y n 0) := by
  unfold real
  rw [Name.eqv_mk]
  apply le_inf
  · refine le_iInf fun n => le_himp_iff.mpr ?_
    have e := same_column (binary_partition v) hy n 0
    simp only [binaryRows,ite_true] at e
    exact (inf_le_inf_right _ (iInf_le _ n)).trans
      (e.le.trans (le_iSup_of_le n (by simp [Name.child,Name.weight])))
  · refine le_iInf fun n => le_himp_iff.mpr ?_
    have e := same_column (binary_partition v) hy n 0
    simp only [binaryRows,ite_true] at e
    exact (inf_le_inf_right _ (iInf_le _ n)).trans
      (e.ge.trans (le_iSup_of_le n (by simp [Name.child])))

theorem Point.power_le_of_cover (U : Point B) {P κ}
    (hp : U.model.IsPowerSetOf P (U.proj naturals)) (cover : BaireCover B κ) :
    U.model.CardinalLessOrEqual U.pairs P (U.proj (ordName κ.ord)) := by
  obtain ⟨F,size,valid,hit⟩ := cover
  let g (i : F) := real (fun n => i.val n 0)
  have sub : U.model.MemberSubset P (U.proj (family g)) := by
    intro a ha
    obtain ⟨x,rfl⟩ := U.onto a
    rw [U.real_of_subset _ ((hp _).mp ha),U.mem,mem_family]
    apply U.mono U.top
    rw [← hit _ (binary_partition (bits x))]
    exact iSup_le fun y => iSup_le fun hy =>
      le_iSup_of_le (⟨y,hy⟩ : F) (read_binary _ (valid y hy))
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,i⟩ := ZF.exists_inclusionInjection zf U.pairs sub
  obtain ⟨_,j⟩ := U.family_le g size
  exact ZF.exists_compositionInjection zf U.pairs i j

end InfinitaryCombinatorics.Forcing.Boolean

import InfinitaryCombinatorics.MAD.PositiveTraceEscape
import InfinitaryCombinatorics.MAD.BlockPresentation
import InfinitaryCombinatorics.MAD.Abundance

/-!
# The remaining escape problem for Fσ P-ideals at 𝔟 = 𝔠

The universal extension statement is equivalent to a single step
where every old member is small. The step requires actual finite
intersections. It cannot be replaced by orthogonality modulo J.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal SetIdeal Invariants
open PcfProject.Ideal (finiteSet)

/-- The right hand side is a test on ordinary almost disjoint families
entirely contained in one ideal. The extension on the left works for
all admissible Fσ P-ideals at once. -/
theorem simultaneous_pideal_extension_iff (bc : boundingNumber = 𝔠) :
    (∀ B : Set (Set ℕ), R0.AlmostDisjoint B → #B < 𝔠 →
      ∃ A, B ⊆ A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
        ∀ J : SetIdeal ℕ, Admissible J → FSigma J → PIdeal J →
          MaximalMod J {a ∈ A | Positive J a} ∧
          ({a ∈ A | Positive J a}.Infinite →
            CompletelySeparableMod J {a ∈ A | Positive J a})) ↔
    (∀ B : Set (Set ℕ), R0.AlmostDisjoint B → #B < 𝔠 →
      ∀ J : SetIdeal ℕ, Admissible J → FSigma J → PIdeal J → SmallFamily J B →
        ∃ Y ∈ Orthogonal B, Positive J Y) := by
  constructor
  · intro extend B hb size J hj hf hp small
    obtain ⟨A,sub,cs,_,_,all⟩ := extend B hb size
    obtain ⟨Y,mem,_⟩ := (all J hj hf hp).1.2 univ hj.1
    refine ⟨Y,fun b hm => cs.1.2.2 _ mem.1 _ (sub hm) ?_,mem.2⟩
    exact fun eq => mem.2 (small _ (eq.symm ▸ hm))
  intro escape B hb size
  let I := {J : SetIdeal ℕ | FSigma J}
  let : Nonempty I := ⟨⟨dyadicWidth,dyadic_fsigma⟩⟩
  have card : #(I × Set ℕ) ≤ 𝔠 := by
    simp only [mk_prod,lift_id,mk_set,mk_nat,two_power_aleph0]
    exact (mul_le_mul' FSigma.card_le le_rfl).trans_eq (mul_eq_self aleph0_lt_continuum.le)
  let P (t : I × Set ℕ) (A : Set (Set ℕ)) :=
    Admissible t.1.val → PIdeal t.1.val → Positive (generatedMod t.1.val A) t.2 →
      ∃ a ∈ A, Positive t.1.val a ∧ a ⊆ t.2
  have step (t : I × Set ℕ) (A : Set (Set ℕ)) (ha : R0.AlmostDisjoint A) (sm : #A < 𝔠) :
      ∃ b, ADFamily (insert b A) ∧ ∀ D, insert b A ⊆ D → P t D := by
    by_cases ok : Admissible t.1.val ∧ PIdeal t.1.val ∧ Positive (generatedMod t.1.val A) t.2
    · obtain ⟨Y,sub,pos,thin⟩ := escape_of_localized_small_family ha.2 (sm.trans_eq bc.symm)
        ok.1 t.1.property.positivePseudointersections
        (fun Z live => escape A ha sm _ (ok.1.localize_positive live)
          (t.1.property.localize Z) (ok.2.1.localize Z)) ok.2.2
      exact ⟨Y,ad_insert_orthogonal ha.2 (pos.infinite ok.1) thin,
        fun _ inc _ _ _ => ⟨Y,inc (mem_insert _ _),pos,sub⟩⟩
    obtain ⟨b,mem⟩ := ha.1.nonempty
    refine ⟨b,?_,?_⟩
    · rw [insert_eq_of_mem mem]
      exact ha.2
    intro D inc hj hp pos
    have le : PcfProject.Ideal.Le (generatedMod t.1.val A) (generatedMod t.1.val D) :=
      generatedMod_le_iff.mpr ⟨le_generatedMod _ _,fun _ h => generatedMod_mem _ (inc (Or.inr h))⟩
    exact (ok ⟨hj,hp,fun hs => pos (le _ hs)⟩).elim
  obtain ⟨A,sub,ad,hit⟩ := run_ad card P hb size step
  have cs : CompletelySeparable A := by
    refine ⟨ad,fun X pos => ?_⟩
    have hj : Admissible (finiteSet ℕ) :=
      ⟨PcfProject.Ideal.finiteSet_isProper,fun _ => finite_singleton _⟩
    have hx : Positive (generatedMod (finiteSet ℕ) A) X := by
      rw [generatedMod_fin]
      exact pos
    obtain ⟨a,ha,_,below⟩ := hit (⟨_,finiteSet_presentation.fsigma⟩,X) hj finite_pIdeal hx
    exact ⟨a,ha,below⟩
  refine ⟨A,sub,cs,cs.mad,cs.card,fun J hj hf hp => ?_⟩
  have refineActive (X : Set ℕ) (pos : Positive (generatedMod J {a ∈ A | Positive J a}) X) :
      ∃ a ∈ {a ∈ A | Positive J a}, a ⊆ X := by
    rw [generatedMod_active] at pos
    obtain ⟨a,ha,pa,below⟩ := hit (⟨J,hf⟩,X) hj hp pos
    exact ⟨a,⟨ha,pa⟩,below⟩
  have maximal := (adMod_active hj ad.2).maximalMod_of_refines refineActive
  exact ⟨maximal,fun inf => ⟨inf,maximal,refineActive⟩⟩

end InfinitaryCombinatorics.MADTheory

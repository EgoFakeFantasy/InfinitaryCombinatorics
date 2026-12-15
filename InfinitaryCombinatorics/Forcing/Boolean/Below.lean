import InfinitaryCombinatorics.Forcing.Boolean.Reweight
import InfinitaryCombinatorics.Forcing.Boolean.ZFC
import Mathlib.Order.CompleteLatticeIntervals

/-! Restriction to a condition in the same external universe.
The Boolean structure is scoped to avoid changing unrelated interval instances. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean.Below
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] (b : B)

scoped instance : CompleteBooleanAlgebra (Set.Iic b) where
  __ := (inferInstance : CompleteLattice (Set.Iic b))
  __ := (inferInstance : DistribLattice (Set.Iic b))
  compl x := ⟨b ⊓ x.valᶜ, inf_le_left⟩
  inf_compl_le_bot x := by
    change x.val ⊓ (b ⊓ x.valᶜ) ≤ ⊥
    rw [← inf_assoc, inf_eq_left.mpr x.property, inf_compl_eq_bot]
  top_le_sup_compl x := by
    change b ≤ x.val ⊔ (b ⊓ x.valᶜ)
    rw [sup_inf_left, sup_compl_eq_top, inf_top_eq]
    exact le_sup_right

/-- Cut every weight by b. The empty meet in the codomain is b. -/
def cut : CompleteLatticeHom B (Set.Iic b) where
  toFun x := ⟨b ⊓ x, inf_le_left⟩
  map_sSup' S := by
    apply Subtype.ext
    rw [Set.Iic.coe_sSup, Set.image_image, sSup_image]
    exact inf_sSup_eq
  map_sInf' S := by
    apply le_antisymm
    · apply le_sInf
      rintro _ ⟨x,hx,rfl⟩
      exact inf_le_inf_left b (sInf_le hx)
    · let g : B → Set.Iic b := fun t => ⟨b ⊓ t,inf_le_left⟩
      change (sInf (g '' S)).val ≤ b ⊓ sInf S
      refine le_inf (sInf (g '' S)).property (le_sInf ?_)
      intro x hx
      have h : sInf (g '' S) ≤ g x := sInf_le (Set.mem_image_of_mem g hx)
      exact (show (sInf (g '' S)).val ≤ b ⊓ x from h).trans inf_le_right

theorem onto : Function.Surjective (cut b) :=
  fun x => ⟨x.val, Subtype.ext (inf_eq_right.mpr x.property)⟩

theorem top_iff (t : Sentence) :
    sentence (Set.Iic b) t = ⊤ ↔ b ≤ sentence B t := by
  rw [← reweight_sentence (cut b) (onto b)]
  exact ⟨fun h => inf_eq_left.mp (congrArg Subtype.val h),
    fun h => Subtype.ext (inf_eq_left.mpr h)⟩

/-- A nonzero sentence value gives a nontrivial relative algebra in which
the sentence and every ZFC axiom are true at the top. -/
theorem realize {t : Sentence} (h : sentence B t ≠ ⊥) :
    Nontrivial (Set.Iic (sentence B t)) ∧
    ∀ s, YesMetaZFC.SetTheory.Theory.insert t ZFC s →
      sentence (Set.Iic (sentence B t)) s = ⊤ := by
  refine ⟨⟨⟨⊤,⊥,fun e => h (congrArg Subtype.val e)⟩⟩,?_⟩
  rintro s (rfl | hs)
  · exact (top_iff _ _).mpr le_rfl
  · exact zfc_top _ s hs

end InfinitaryCombinatorics.Forcing.Boolean.Below

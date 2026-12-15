import InfinitaryCombinatorics.Forcing.Boolean.Substitution
import InfinitaryCombinatorics.Forcing.Projection

/-! Mixing and the maximum principle. Refinement takes place on the
small range of the predicate, even when its domain is the full hierarchy. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B]

namespace Name

theorem of_mem {x y : Name B} {b : B}
    (h : ∀ t, b ⊓ mem t x ≤ mem t y) (k : ∀ t, b ⊓ mem t y ≤ mem t x) :
    b ≤ eqv x y := by
  cases x with
  | mk I f p =>
    rw [eqv_mk]
    apply le_inf
    · refine le_iInf fun i => le_himp_iff.mpr ?_
      exact (inf_le_inf_left b (show p i ≤ mem (f i) (mk I f p) from
        le_iSup_of_le i (by simp [child, weight]))).trans (h _)
    · refine le_iInf fun j => le_himp_iff.mpr ?_
      have e := (inf_le_inf_left b (show y.weight j ≤ mem (y.child j) y from
        le_iSup_of_le j (by simp))).trans (k _)
      simp only [mem, symm (y.child j)] at e
      exact e

def mix (x : I → Name B) (w : I → B) : Name B :=
  mk (Σ i, (x i).idx) (fun p => (x p.1).child p.2)
    (fun p => w p.1 ⊓ (x p.1).weight p.2)

theorem mem_mix (t : Name B) (x : I → Name B) (w : I → B) :
    mem t (mix x w) = ⨆ i, w i ⊓ mem t (x i) := by
  simp only [mem, mix, idx, weight, child, iSup_sigma, inf_iSup_eq, inf_assoc]

theorem mix_eq (x : I → Name B) (w : I → B)
    (dis : ∀ i j, i ≠ j → w i ⊓ w j = ⊥) (i : I) :
    w i ≤ eqv (x i) (mix x w) := by
  apply of_mem
  · intro t
    rw [mem_mix]
    exact le_iSup (fun j => w j ⊓ mem t (x j)) i
  · intro t
    rw [mem_mix, inf_iSup_eq]
    refine iSup_le fun j => ?_
    by_cases hij : i = j
    · subst j
      exact inf_le_right.trans inf_le_right
    rw [← inf_assoc, dis i j hij, bot_inf_eq]
    exact bot_le

end Name

instance : Nonempty (Name B) := ⟨.mk PEmpty PEmpty.elim PEmpty.elim⟩

/-- A single witness attains the join. The antichain need only decide
the predicate below its join, so every candidate receives the same
complementary piece before applying the small refinement theorem. -/
theorem maximum (P : Name B → B)
    (congr : ∀ x y, Name.eqv x y ⊓ P x ≤ P y) :
    ∃ x, P x = ⨆ y, P y := by
  let R := Set.range P
  choose x hx using fun i : R => i.property
  let a := ⨆ y, P y
  let v (i : R) := i.val ⊔ aᶜ
  have total : (⨆ i, v i) = ⊤ := by
    obtain ⟨z⟩ := (inferInstance : Nonempty (Name B))
    apply top_unique
    rw [← sup_compl_eq_top (x := a)]
    exact sup_le (iSup_le fun y => le_iSup_of_le (⟨P y, y, rfl⟩ : R) le_sup_left)
      (le_iSup_of_le (⟨P z, z, rfl⟩ : R) le_sup_right)
  obtain ⟨w, le, top, dis⟩ := refine_cover v total
  refine ⟨Name.mix x w, le_antisymm (le_iSup P _) ?_⟩
  change a ≤ _
  calc
    a = a ⊓ ⨆ i, w i := by rw [top, inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      refine iSup_le fun i => (le_inf (inf_le_right.trans (Name.mix_eq x w dis i)) ?_).trans
        (congr (x i) _)
      rw [hx]
      exact (inf_le_inf_left a (le i)).trans (by
        unfold v
        rw [inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
        exact inf_le_right)

end InfinitaryCombinatorics.Forcing.Boolean

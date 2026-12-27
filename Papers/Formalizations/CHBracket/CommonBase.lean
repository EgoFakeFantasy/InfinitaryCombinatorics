import Formalizations.CHBracket.DenseLink

/-!
# A common dense target for equivalent forcings

Map the two preorders into the nonzero part of a single Boolean
completion. Both induced isomorphisms realize the prescribed
isomorphism of the base algebras.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {H K I Y : Type} [Preorder H] [Preorder K]

namespace DenseLink

abbrev Nonzero (H : Type) [Preorder H] := {b : Completion H // b ≠ ⊥}

theorem cone_order (p q : Nonzero K) : cone p ≤ cone q ↔ p.val ≤ q.val := by
  refine ⟨fun h => ?_,fun l => cone_mono (show p ≤ q from l)⟩
  have k : p.val ⊓ q.valᶜ = ⊥ := by
    by_contra e
    let r : Nonzero K := ⟨p.val ⊓ q.valᶜ,e⟩
    have rp : r ≤ p := show p.val ⊓ q.valᶜ ≤ p.val from inf_le_left
    obtain ⟨s,sr,sq⟩ := common ((cone_mono rp).trans h)
    have t : s.val ≤ q.valᶜ := le_trans (show s.val ≤ r.val from sr) inf_le_right
    exact s.property (bot_unique ((le_inf (show s.val ≤ q.val from sq) t).trans inf_compl_eq_bot.le))
  exact compl_compl q.val ▸ le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr k)

def via (e : Completion H ≃o Completion K) (p : H) : Nonzero K :=
  ⟨e (cone p),fun h => cone_pos p (e.injective (h.trans (map_bot e).symm))⟩

theorem via_link (e : Completion H ≃o Completion K) : DenseLink (via e) where
  mono := fun _ _ l => e.monotone (cone_mono l)
  dense q := by
    have ne : e.symm q.val ≠ ⊥ := fun h =>
      q.property (e.symm.injective (h.trans (map_bot e.symm).symm))
    obtain ⟨_,⟨p,rfl⟩,l⟩ := cone_dense.2 _ ne
    exact ⟨p,e.le_symm_apply.mp l⟩
  reflects l := e.le_iff_le.mp l

theorem canonical (H : Type) [Preorder H] : DenseLink (via (OrderIso.refl (Completion H))) :=
  via_link _

theorem canonical_cone (p : Nonzero K) :
    (canonical K).iso (cone p) = p.val := by
  apply completion_ext
  intro q
  change cone q ≤ (canonical K).projection.embed (cone p) ↔ _
  rw [IsProjection.cone_embed,cone_order]
  rfl

theorem agree (e : Completion H ≃o Completion K) (b : Completion (Nonzero K)) :
    e ((via_link e).iso b) = (canonical K).iso b := by
  apply e.symm.injective
  rw [OrderIso.symm_apply_apply]
  apply completion_ext
  intro p
  change cone p ≤ (via_link e).projection.embed b ↔ _
  rw [IsProjection.cone_embed,e.le_symm_apply]
  change cone (via e p) ≤ b ↔ (via e p).val ≤ _
  rw [← canonical_cone,(canonical K).iso.le_iff_le]

end DenseLink

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

import Formalizations.CHBracket.Tower

/-!
# Comparison of two presentations of a forcing

The order on the source need not be separative. A comparison in the
target need only imply an inclusion of regular open cones. The resulting
isomorphism is canonical on all source conditions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Forcing
open scoped Classical
noncomputable section

variable {Q R : Type} [Preorder Q] [Preorder R]

structure DenseLink (f : Q → R) : Prop where
  mono : Monotone f
  dense : ∀ r, ∃ q, f q ≤ r
  reflects : ∀ {p q}, f p ≤ f q → cone p ≤ cone q

namespace DenseLink
variable {f : Q → R} (h : DenseLink f)

theorem common {P : Type} [Preorder P] {p q : P} (e : cone p ≤ cone q) :
    Compatible p q := cone_compat.mp (by rw [inf_eq_left.mpr e]; exact cone_pos _)

include h

theorem projection : IsProjection f where
  mono := h.mono
  dense := h.dense
  lift := by
    intro p r e
    obtain ⟨q,u⟩ := h.dense r
    obtain ⟨s,sq,sp⟩ := common (h.reflects (u.trans e))
    exact ⟨s,sp,(h.mono sq).trans u⟩

theorem on_cones (q : Q) : h.projection.embed (cone (f q)) = cone q := by
  refine le_antisymm (order_on_cones fun p l => cone_le_of_dense fun s sp => ?_)
    (h.projection.cone_embed.mpr le_rfl)
  obtain ⟨r,rs,rq⟩ := common (h.projection.cone_embed.mp ((cone_mono sp).trans l))
  obtain ⟨t,le⟩ := h.dense r
  obtain ⟨u,ut,us⟩ := common (h.reflects (le.trans rs))
  exact ⟨u,us,(cone_mono ut).trans (h.reflects (le.trans rq))⟩

theorem onto : Function.Surjective h.projection.embed := by
  intro b
  refine ⟨⨆ q : {q : Q // cone q ≤ b}, cone (f q.val),?_⟩
  rw [map_iSup]
  simp only [h.on_cones]
  exact le_antisymm (iSup_le fun q => q.property)
    (order_on_cones fun q e => le_iSup_of_le (⟨q,e⟩ : {q : Q // cone q ≤ b}) le_rfl)

end DenseLink

def DenseLink.iso {f : Q → R} (h : DenseLink f) : Completion R ≃o Completion Q :=
  OrderIso.ofBijective h.projection.embed ⟨h.projection.injective,h.onto⟩ fun a b =>
    ⟨fun e => inf_eq_left.mp (h.projection.injective
      ((map_inf _ a b).trans (inf_eq_left.mpr e))),fun e => OrderHomClass.mono h.projection.embed e⟩

theorem DenseLink.iso_cone {f : Q → R} (h : DenseLink f) (q : Q) :
    h.iso (cone (f q)) = cone q := h.on_cones q

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

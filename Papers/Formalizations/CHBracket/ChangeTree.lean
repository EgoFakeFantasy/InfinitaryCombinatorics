import Formalizations.CHBracket.SacksStep
import Formalizations.CHBracket.DenseLink

/-!
# Change of presentation for perfect-tree names

A dense map between the base preorders induces a dense map on the
two-step forcings. The base preorders need not be separative.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {H K I Y : Type} [Preorder H] [Preorder K]

namespace Trees.Step

def transport (e : Completion H ≃o Completion K) (p : Step H) (q : K)
    (l : cone q ≤ e (cone p.base)) : Step K where
  base := q
  tree u := cone q ⊓ e (p.tree u)
  empty := by rw [p.empty,inf_eq_left.mpr l]
  short h := inf_le_inf_left _ (e.monotone (p.short h))
  perfect u := by
    have k := inf_le_inf_left (cone q) (e.monotone (p.perfect u))
    rw [_root_.map_iSup,inf_iSup_eq] at k
    refine k.trans (iSup_mono fun d => ?_)
    rw [InfHomClass.map_inf]
    exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (inf_le_right.trans inf_le_right))

variable {f : H → K} (h : DenseLink f)

def change (p : Step H) : Step K :=
  transport h.iso.symm p (f p.base) ((h.iso.le_symm_apply).mpr (h.iso_cone _).le)

theorem change_tree (p : Step H) (u) :
    h.iso ((change h p).tree u) = p.tree u := by
  change h.iso (cone (f p.base) ⊓ h.iso.symm _) = _
  rw [InfHomClass.map_inf,h.iso_cone,OrderIso.apply_symm_apply,inf_eq_right.mpr (p.below _)]

theorem change_iff {p q : Step H} : change h p ≤ change h q ↔
    f p.base ≤ f q.base ∧ p.tree ≤ q.tree := by
  refine and_congr_right fun _ => forall_congr' fun u => ?_
  change (change h p).tree u ≤ (change h q).tree u ↔ p.tree u ≤ q.tree u
  rw [← h.iso.le_iff_le,change_tree,change_tree]

theorem change_mono : Monotone (change h) :=
  fun _ _ e => (change_iff h).mpr ⟨h.mono e.1,e.2⟩

theorem change_dense (p : Step K) : ∃ q, change h q ≤ p := by
  obtain ⟨q,l⟩ := h.dense p.base
  have a : cone q ≤ h.iso (cone p.base) :=
    (h.iso_cone _).symm.le.trans (h.iso.monotone (cone_mono l))
  refine ⟨transport h.iso p q a,l,fun u => ?_⟩
  rw [← h.iso.le_iff_le,change_tree]
  exact inf_le_right

theorem change_reflects {p q : Step H} (e : change h p ≤ change h q) : cone p ≤ cone q := by
  refine cone_le_of_dense fun r l => ?_
  obtain ⟨a,b⟩ := (change_iff h).mp (((change_mono h) l).trans e)
  obtain ⟨s,sr,sq⟩ := DenseLink.common (h.reflects a)
  exact ⟨restrict sr,⟨sr,fun _ => inf_le_right⟩,cone_mono ⟨sq,fun u => inf_le_right.trans (b u)⟩⟩

theorem change_link : DenseLink (change h) where
  mono := change_mono h
  dense := change_dense h
  reflects := change_reflects h

theorem change_commutes (b : Completion K) :
    (change_link h).iso (projection.embed b) = projection.embed (h.iso b) := by
  apply completion_ext
  intro p
  change cone p ≤ (change_link h).projection.embed _ ↔
    cone p ≤ projection.embed (h.projection.embed _)
  rw [IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed]
  rfl

end Trees.Step

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

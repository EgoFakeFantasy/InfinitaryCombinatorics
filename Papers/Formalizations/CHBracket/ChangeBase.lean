import Formalizations.CHBracket.CollapseStep
import Formalizations.CHBracket.DenseLink

/-!
# Transport of a countable partial map name

A change of Boolean base transports the countable domain witness
along with all values. Both can be restricted to any stronger cone.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {H K I Y : Type} [Preorder H] [Preorder K]

namespace CollapseStep

def transport (e : Completion H ≃o Completion K) (p : CollapseStep H I Y) (q : K) :
    CollapseStep K I Y where
  base := q
  value i y := cone q ⊓ e (p.value i y)
  below _ _ := inf_le_left
  unique i a b ne := by
    refine bot_unique ((inf_le_inf inf_le_right inf_le_right).trans ?_)
    rw [← map_inf,p.unique i a b ne,map_bot]
  countable := by
    obtain ⟨v,u,h⟩ := p.countable
    refine ⟨fun n a => e (v n a),⟨fun n => ?_,fun n a b ne => ?_⟩,fun i y => ?_⟩
    · rw [← map_iSup,u.1,map_top]
    · rw [← map_inf,u.2 _ _ _ ne,map_bot]
    rw [← map_iSup]
    exact inf_le_right.trans (e.monotone (h _ _))

variable {f : H → K} (h : DenseLink f)

def change (p : CollapseStep H I Y) : CollapseStep K I Y :=
  transport h.iso.symm p (f p.base)

theorem change_value (p : CollapseStep H I Y) (i : I) (y : Y) :
    h.iso ((change h p).value i y) = p.value i y := by
  change h.iso (cone (f p.base) ⊓ h.iso.symm _) = _
  rw [map_inf,h.iso_cone,OrderIso.apply_symm_apply,inf_eq_right.mpr (p.below _ _)]

theorem change_iff {p q : CollapseStep H I Y} : change h p ≤ change h q ↔
    f p.base ≤ f q.base ∧ ∀ i y, cone p.base ⊓ q.value i y ≤ p.value i y := by
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun y => ?_
  change cone (f p.base) ⊓ (change h q).value i y ≤ (change h p).value i y ↔ _
  rw [← h.iso.le_iff_le,map_inf,h.iso_cone,change_value,change_value]

theorem change_mono : Monotone (change (I := I) (Y := Y) h) :=
  fun _ _ e => (change_iff h).mpr ⟨h.mono e.1,e.2⟩

theorem change_dense (p : CollapseStep K I Y) : ∃ q, change h q ≤ p := by
  obtain ⟨q,l⟩ := h.dense p.base
  refine ⟨transport h.iso p q,l,fun i y => ?_⟩
  change cone (f q) ⊓ p.value i y ≤ (change h _).value i y
  rw [← h.iso.le_iff_le,map_inf,h.iso_cone,change_value]
  exact le_rfl

theorem change_reflects {p q : CollapseStep H I Y} (e : change h p ≤ change h q) :
    cone p ≤ cone q := by
  refine cone_le_of_dense fun r l => ?_
  obtain ⟨a,b⟩ := (change_iff h).mp (((change_mono h) l).trans e)
  obtain ⟨s,sr,sq⟩ := DenseLink.common (h.reflects a)
  refine ⟨r.strengthen s,⟨sr,fun _ _ => le_rfl⟩,cone_mono ⟨sq,fun i y => ?_⟩⟩
  exact le_inf inf_le_left ((inf_le_inf (cone_mono sr) le_rfl).trans (b _ _))

theorem change_link : DenseLink (change (I := I) (Y := Y) h) where
  mono := change_mono h
  dense := change_dense h
  reflects := change_reflects h

theorem change_commutes (b : Completion K) :
    (change_link (I := I) (Y := Y) h).iso (projection.embed b) =
      projection.embed (h.iso b) := by
  apply completion_ext
  intro p
  change cone p ≤ (change_link h).projection.embed _ ↔
    cone p ≤ projection.embed (h.projection.embed _)
  rw [IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed,IsProjection.cone_embed]
  rfl

end CollapseStep

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

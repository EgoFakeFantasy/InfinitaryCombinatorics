import InfinitaryCombinatorics.Constructible.MorassTwoCommonFactor
import InfinitaryCombinatorics.Constructible.MorassTwoDrawingInterpolation

/-! # The physical cut in ordinal coordinates

The upper anchor is determined by an omitted position.
An old label is below the cut precisely when it lies below
every old mark whose new position is above that position.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals
variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ δ β ν α κ : Ordinal.{u}}
variable {om h a i D A N U H F K W R t m g f c : M.Domain}
variable {p : σ.ToType ↪o δ.ToType} {q : σ.ToType ↪o β.ToType}
  {r : δ.ToType ↪o ν.ToType} {s : β.ToType ↪o ν.ToType}

theorem Represents.fits_marks (a : E.Represents f p) (b : E.Represents t q)
    (d : E.Represents m r) :
    FitsMarks_d m f t ↔ ∀ j ∈ orderGaps q, p j ∈ orderGaps r := by
  refine ⟨fun h j k => (d.order_gaps _).mp (h _ _ (a.2 j) ((b.order_gaps _).mpr k)),?_⟩
  intro h i x e k
  obtain ⟨j,rfl,rfl⟩ := a.pair e
  exact (d.order_gaps _).mpr (h _ ((b.order_gaps _).mp k))

theorem Represents.marking (a : E.Represents f p) (b : E.Represents t q) :
    MarkSpan E.zf (E.val σ) (E.val δ) (E.val β) f t :=
  ⟨E.ordinal _,E.ordinal _,E.ordinal _,a.arrow,b.arrow⟩

theorem Represents.cut_anchor (a : E.Represents f p) (b : E.Represents t q)
    {z : β.ToType} (d : MarkCut_d (E.val δ) f t (E.point z) c)
    {i : σ.ToType} (eq : c = E.point (p i)) : z < q i := by
  subst c
  rcases lt_trichotomy z (q i) with l|l|l
  · exact l
  · exact (d.1 _ (l.symm ▸ b.2 i)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _
    ((d.2.2 _ _ _ (a.2 i) (b.2 i)).mp (E.point_lt.mpr l))).elim

theorem Represents.below_mark_cut (a : E.Represents f p) (b : E.Represents t q)
    {z : β.ToType} (d : MarkCut_d (E.val δ) f t (E.point z) c) (x : δ.ToType) :
    M.mem (E.point x) c ↔ ∀ i, z < q i → x < p i := by
  constructor
  · intro l i zi
    refine lt_of_not_ge fun h => zi.asymm (E.point_lt.mp ((d.2.2 _ _ _ (a.2 i) (b.2 i)).mpr ?_))
    rcases h.eq_or_lt with e|e
    · exact e.symm ▸ l
    exact (((a.marking b).bound d).ord (E.ordinal _)).transitive _ l _ (E.point_lt.mpr e)
  intro h
  rcases d.2.1 with e|⟨_,m⟩
  · exact e.symm ▸ E.point_mem x
  obtain ⟨i,_,e⟩ := a.pair m
  rw [e]
  exact E.point_lt.mpr (h _ (a.cut_anchor b d e))

end Ordinals
end InfinitaryCombinatorics.Constructible

import InfinitaryCombinatorics.Constructible.MorassTwoNativeCut

/-! # Native marked squares with the prescribed cut convention

All four maps have graphs in the model. The second condition
says exactly where to put a point that has no mark. It also
excludes any unwanted intersection of the two images.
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

def IsMarkedAmalgam (p : σ.ToType ↪o δ.ToType) (q : σ.ToType ↪o β.ToType)
    (r : δ.ToType ↪o ν.ToType) (s : β.ToType ↪o ν.ToType) : Prop :=
  (∀ i, s (q i) = r (p i)) ∧
    ∀ z ∉ Set.range q, ∀ x, (∀ i, z < q i → x < p i) → r x < s z

theorem Represents.clean_marks (a : E.Represents f p) (b : E.Represents t q)
    (d : E.Represents m r) (e : E.Represents g s) :
    CleanMarks_d (E.val δ) (E.val β) (E.val ν) m f t g ↔ IsMarkedAmalgam p q r s := by
  constructor
  · intro h
    refine ⟨fun i => E.point_inj (e.arrow.eq (e.2 _) (h.2.1 _ _ _ _ (a.2 i) (b.2 i) (d.2 _))),?_⟩
    intro z hole x l
    have omitted : Omitted_d t (E.point z) := fun i iz => hole ((b.range_iff _).mpr ⟨i,iz⟩)
    obtain ⟨_,cut⟩ := (a.marking b).cut (E.point_mem _) omitted
    exact E.point_lt.mp ((h.2.2 _ _ _ (e.2 z) cut).1 _
      ((a.below_mark_cut b cut x).mpr l) _ (d.2 x))
  rintro ⟨sq,prior⟩
  refine ⟨e.arrow,?_,?_⟩
  · intro _ _ _ _ ix iz xy
    obtain ⟨i,rfl,rfl⟩ := a.pair ix
    rw [b.arrow.eq iz (b.2 _),d.arrow.eq xy (d.2 _),← sq]
    exact e.2 _
  intro _ _ c zy cut
  obtain ⟨z,rfl,rfl⟩ := e.pair zy
  have hole : z ∉ Set.range q := by
    intro v
    obtain ⟨_,k⟩ := (b.range_iff _).mp v
    exact cut.1 _ k
  constructor
  · intro _ l _ uv
    obtain ⟨x,rfl,rfl⟩ := d.pair uv
    exact E.point_lt.mpr (prior _ hole _ ((a.below_mark_cut b cut x).mp l))
  intro _ uv
  rcases cut.2.1 with h|⟨_,j⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP E.zf) _ (h ▸ (d.1.bound_l uv).1)).elim
  obtain ⟨i,_,h⟩ := a.pair j
  have above := a.cut_anchor b cut h
  subst c
  rw [d.arrow.eq uv (d.2 _),← sq]
  exact E.point_lt.mpr (s.strictMono above)

theorem Represents.only_marks (a : E.Represents f p) (b : E.Represents t q)
    (d : E.Represents m r) (e : E.Represents g s) (h : IsMarkedAmalgam p q r s)
    {x : δ.ToType} {z : β.ToType} : r x = s z ↔ ∃ i, p i = x ∧ q i = z := by
  constructor
  · intro eq
    have clean := (a.clean_marks b d e).mpr h
    obtain ⟨_,ix,iz⟩ := (a.marking b).intersection (E.ordinal _) d.arrow clean (d.2 x)
      (show Rd_entry_d (E.point z) (E.point (r x)) g by rw [eq]; exact e.2 _)
    obtain ⟨i,rfl,l⟩ := a.pair ix
    exact ⟨i,E.point_inj l.symm,E.point_inj (b.arrow.eq (b.2 i) iz)⟩
  rintro ⟨i,rfl,rfl⟩
  exact (h.1 _).symm

end Ordinals
end InfinitaryCombinatorics.Constructible

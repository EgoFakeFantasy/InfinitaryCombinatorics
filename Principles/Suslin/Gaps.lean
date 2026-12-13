import Line

/-! At a stage with old marks U, points are equivalent when they lie
on the same side of every mark. We use only classes with interior. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate SameCut[M] / sameCut_m (L U x y) in M :=
  ⟪∀ m ∈ U, entry_sat_l(x, m, L) ↔ entry_sat_l(y, m, L)⟫

set_predicate Live[M] / live_m (X L U x) in M :=
  ⟪∃ a ∈ X, ∃ b ∈ X, entry_sat_l(a, x, L) ∧ entry_sat_l(x, b, L) ∧
    SameCut(L, U, x, a) ∧ SameCut(L, U, x, b)⟫

set_predicate GapClass[M] / gapClass_m (X L U x T) in M :=
  ⟪∀ y, y ∈ T ↔ (y ∈ X ∧ Live(X, L, U, y) ∧ SameCut(L, U, x, y))⟫

set_predicate Selected[M] / selected_m (X L U G x) in M :=
  ⟪Live(X, L, U, x) ∧ ∃ T, GapClass(X, L, U, x, T) ∧ entry_sat_l(T, x, G)⟫

end

variable {M : Structure.{u}} {X L U V x y z a b : M.Domain}

theorem SameCut.symm (h : SameCut M L U x y) : SameCut M L U y x :=
  fun m hm => (h m hm).symm

theorem SameCut.trans (h : SameCut M L U x y) (g : SameCut M L U y z) :
    SameCut M L U x z := fun m hm => (h m hm).trans (g m hm)

theorem SameCut.restrict (h : SameCut M L V x y) (s : M.MemberSubset U V) :
    SameCut M L U x y := fun m hm => h m (s m hm)

theorem Live.restrict (h : Live M X L V x) (s : M.MemberSubset U V) :
    Live M X L U x := by
  obtain_dep ⟨l, hl, r, hr, lx, xr, xl, rx⟩ := h
  exact ⟨l, hl, r, hr, lx, xr, xl.restrict s, rx.restrict s⟩

theorem Live.fresh (h : Live M X L U x) (o : DenseOrder M X L) (hx : M.mem x X) :
    ¬ M.mem x U := by
  obtain_dep ⟨l, _, _, _, lx, _, xl, _⟩ := h
  exact fun hu => o.1 x hx ((xl x hu).mpr lx)

theorem betweenCut (o : DenseOrder M X L) (sub : M.MemberSubset U X)
    (ha : M.mem a X) (hb : M.mem b X) (hz : M.mem z X)
    (az : Entry_d M a z L) (zb : Entry_d M z b L)
    (xa : SameCut M L U x a) (xb : SameCut M L U x b) : SameCut M L U x z :=
  fun m hm => ⟨fun xm => o.2.1 z hz b hb m (sub m hm) zb ((xb m hm).mp xm),
    fun zm => (xa m hm).mpr (o.2.1 a ha z hz m (sub m hm) az zm)⟩

theorem liveOfGap (o : DenseOrder M X L) (sub : M.MemberSubset U X)
    (ha : M.mem a X) (hb : M.mem b X) (ab : Entry_d M a b L)
    (gap : ∀ z, M.mem z U → Entry_d M a z L → Entry_d M z b L → False) :
    ∃ x, M.mem x X ∧ Live M X L U x := by
  obtain_dep ⟨x, hx, ax, xb⟩ := o.2.2.2 a ha b hb ab
  obtain_dep ⟨r, hr, xr, rb⟩ := o.2.2.2 x hx b hb xb
  have cut y (hy : M.mem y X) (ay : Entry_d M a y L) (yb : Entry_d M y b L) :
      SameCut M L U a y := by
    intro m hm
    refine ⟨fun am => ?_, fun ym => o.2.1 a ha y hy m (sub m hm) ay ym⟩
    rcases o.2.2.1 y hy m (sub m hm) with ym | eq | my
    · exact ym
    · exact False.elim (gap m hm am (eq ▸ yb))
    · exact False.elim (gap m hm am (o.2.1 m (sub m hm) y hy b hb my yb))
  have xa := (cut x hx ax xb).symm
  exact ⟨x, hx, a, ha, r, hr, ax, xr, xa, xa.trans (cut r hr (o.2.1 a ha x hx r hr ax xr) rb)⟩

end InfinitaryCombinatorics.Suslin

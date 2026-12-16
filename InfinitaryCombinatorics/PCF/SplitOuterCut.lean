import InfinitaryCombinatorics.PCF.SplitBoundary

/-!
# Outer exactness at the same supplied cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitScales.outer (w : SplitScales J D E π s)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g)
    (hz : SplitBoundary J D s z g) :
    ScaleCut J f α (sectionOrd z) := by
  classical
  refine ⟨fun y => (w.boundary_test hz (f y.val)).mp (h.1 y),?_⟩
  intro d hd
  let u : Section a := fun i => if h : d i < sectionOrd z i then
    Ordinal.ToType.mk ⟨d i,h.trans (Ordinal.ToType.mk.symm (z i)).property⟩ else z i
  have he : J.Eventually fun i => sectionOrd u i = d i := by
    apply J.eventually_mono hd
    intro i hi
    unfold sectionOrd at hi
    simp only [sectionOrd,u,dif_pos hi,OrderIso.symm_apply_apply]
  have hu : LtMod J (sectionOrd u) (sectionOrd z) :=
    J.eventually_mono (J.eventually_and he hd) fun _ h => h.1.trans_lt h.2
  obtain ⟨y,hy⟩ := h.2 _ ((w.boundary_test hz u).mpr hu)
  exact ⟨y,J.eventually_mono (J.eventually_and he ((w.compare u (f y.val)).mp hy))
    fun _ h => h.1.symm.trans_lt h.2⟩

theorem SplitBoundary.upper (hz : SplitBoundary J D s z g) :
    J.Eventually fun i => OrdinalProduct.Upper (D i)
      (fun y : Iio (z i) => ordinalRows (s i) y.val) g :=
  J.eventually_mono hz fun _ h y => (h _).mp y.property

end InfinitaryCombinatorics.PCF

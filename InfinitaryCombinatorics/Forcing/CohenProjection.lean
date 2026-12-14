import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.Counting
import Mathlib.Data.Finset.Preimage

/-! Restriction along an injection of Cohen coordinates, including
an empty subproduct. The embedding is complete on arbitrary joins. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {I J : Type u} (e : J ↪ I)

private def label : J × ℕ ↪ I × ℕ :=
  ⟨fun x => (e x.1,x.2),fun _ _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (congrArg (Prod.snd : I × ℕ → ℕ) h)⟩

noncomputable def restrict (p : Poset I) : Poset J :=
  OrderDual.toDual ⟨(graph p).preimage (label e) (label e).injective.injOn,by
    intro j a b ha hb
    have eq := Finset.mem_preimage.mp ha
    have eq' := Finset.mem_preimage.mp hb
    exact assigns p (e j) a b eq eq'⟩

theorem mem_restrict {p : Poset I} {j : J} {a : ℕ} :
    (j,a) ∈ graph (restrict e p) ↔ (e j,a) ∈ graph p :=
  Finset.mem_preimage (hf := (label e).injective.injOn)

def rename (q : Poset J) : Poset I :=
  OrderDual.toDual ⟨(graph q).map (label e),by
    intro i a b ha hb
    obtain ⟨⟨j,m⟩,hj,h⟩ := Finset.mem_map.mp ha
    obtain ⟨⟨k,n⟩,hk,l⟩ := Finset.mem_map.mp hb
    change (e j,m) = (i,a) at h
    change (e k,n) = (i,b) at l
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨lk,rfl⟩ := Prod.mk.inj l
    obtain rfl := e.injective lk
    exact assigns q _ _ _ hj hk⟩

theorem restriction : IsProjection (restrict e) where
  mono := by
    intro p q l
    apply stronger.mpr
    rintro ⟨j,a⟩ h
    exact (mem_restrict e).mpr (stronger.mp l ((mem_restrict e).mp h))
  dense q := by
    refine ⟨rename e q,stronger.mpr ?_⟩
    rintro ⟨j,a⟩ h
    exact (mem_restrict e).mpr (Finset.mem_map_of_mem (label e) h)
  lift p q l := by
    have c : Compatible (rename e q) p := by
      apply compatible
      intro i a b ha hb
      obtain ⟨⟨j,m⟩,hj,h⟩ := Finset.mem_map.mp ha
      change (e j,m) = (i,a) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact assigns q _ _ _ hj (stronger.mp l ((mem_restrict e).mpr hb))
    obtain ⟨r,rq,rp⟩ := c
    refine ⟨r,rp,stronger.mpr ?_⟩
    rintro ⟨j,a⟩ h
    exact (mem_restrict e).mpr (stronger.mp rq (Finset.mem_map_of_mem (label e) h))

theorem algebra_mono {I J : Type} (le : #J ≤ #I) : #(Algebra J) ≤ #(Algebra I) := by
  obtain ⟨f⟩ := le
  exact mk_le_of_injective (restriction (label f)).injective

end Cohen


end InfinitaryCombinatorics.Forcing

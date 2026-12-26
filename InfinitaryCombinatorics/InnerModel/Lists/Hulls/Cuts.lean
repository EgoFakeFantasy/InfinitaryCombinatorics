import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Maps

/-! # Transport of complete cuts

An input can occur several times in the range. Transport the defining
row predicate for every input of the segment, without making any
choice of a strictly increasing enumeration.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (a : WindowData k X G F s D p l) (b : WindowData k Y R T s E q l)
    (m : WindowMap k X G F s p Y R T q l j)
include a b m

theoremₛ WindowMap.forward (il : M.MemberSubset i l)
    (h : WindowHull (M := M) X G F s D p i H) (t : WindowHull (M := M) Y R T s E q i K)
    (de : Sends M j D E) (xx : Rd_entry_d x x j) (xh : M.mem x H) : M.mem x K := by
  haveₛ⟨y,yk,xy⟩ := (m.compare Z a b il h t de).1 _ xh
  exact m.map.inject.1.1.2 x y x xy xx ▸ yk

theoremₛ WindowMap.segment (il : M.MemberSubset i l)
    (h : WindowHull (M := M) X G F s D p i H) (t : WindowHull (M := M) Y R T s E q i K)
    (de : Sends M j D E) (ed : Hits M j D E) (xx : Rd_entry_d x x j) :
    M.mem x H ↔ M.mem x K := by
  refine ⟨m.forward Z a b il h t de xx,fun xk => ?_⟩
  haveₛ⟨y,yh,yx⟩ := (m.compare Z a b il h t de).2 ed _ xk
  exact m.map.inject.2 y x x yx xx ▸ yh

theoremₛ WindowMap.row (il : M.MemberSubset i l)
    (de : Sends M j D E) (ed : Hits M j D E) (fixed : ∀ x, M.mem x ξ → Rd_entry_d x x j) :
    WindowRow (M := M) X G F s D p ξ i y ↔ WindowRow (M := M) Y R T s E q ξ i y := by
  constructor
  · rintro ⟨H,h,r⟩
    haveₛ⟨K,t⟩ := b.window Z il
    exact ⟨K,t,fun x => (r x).trans (and_congr_right fun hx =>
      m.segment Z a b il h t de ed (fixed _ hx))⟩
  · rintro ⟨K,t,r⟩
    haveₛ⟨H,h⟩ := a.window Z il
    exact ⟨H,h,fun x => (r x).trans (and_congr_right fun hx =>
      (m.segment Z a b il h t de ed (fixed _ hx)).symm)⟩

theoremₛ WindowMap.trace (ol : M.IsOrdinal l)
    (de : Sends M j D E) (ed : Hits M j D E) (fixed : ∀ x, M.mem x ξ → Rd_entry_d x x j) :
    WindowTrace (M := M) X G F s D p ξ l B ↔ WindowTrace (M := M) Y R T s E q ξ l B := by
  refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun i => and_congr_right fun il =>
    m.row Z a b (ol.transitive _ il) de ed fixed

omit a b m in
theoremₛ WindowHull.shrink (h : WindowHull (M := M) X G F s E p i H)
    (t : WindowHull (M := M) X G F s D p i K) (ed : M.MemberSubset E D) : M.MemberSubset H K := by
  haveₛ⟨_,u,h⟩ := h
  haveₛ⟨_,v,t⟩ := t
  have sub := high_mono u v (fun _ a => a) v.2.1
  exact h.2.2.2.2 K t.1 (fun _ z => t.2.1 _ (ed _ z)) (fun _ z => t.2.2.1 _ (sub _ z)) t.2.2.2.1

end InfinitaryCombinatorics.DoddJensen.Guessing

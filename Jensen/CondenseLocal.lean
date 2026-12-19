import CondenseHeight

/-! # Locality of base closure at a limit

Every individual test has finite support. To transport closure, work
in a marked level containing that support (or its inverse image).
This works for arbitrary subsets of the hull, in both directions. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

theoremₛ floor_of_local (Z : M.Models ZF) (hw : M.IsOmega ω)
    (loc : ∀ p, Finite_d (pairs Z) ω p → M.MemberSubset p X →
      ∃ δ V N s, Layer_d (pairs Z) ω δ V N ∧ M.MemberSubset p V ∧
        Slice_d X V s ∧ Floor_d (pairs Z) ω V s) :
    Floor_d (pairs Z) ω U X := by
  constructor
  · obtainₛ D, emp := ⟪∅[M]⟫
    obtain ⟨_,_,_,_,_,_,c,f⟩ := loc D (ZF.finite_empty_l (pairs Z) Z hw emp)
      (fun x e => (emp x e).elim)
    exact sub_comp f.1 c.left
  intro n nw m i x y k a b z u g
  obtain ⟨p,fp,px,t⟩ := u.support Z hw
  obtain ⟨_,_,_,_,l,pv,c,f⟩ := loc p fp px
  have ps : M.MemberSubset p _ := fun w wp => (c w).mpr ⟨px _ wp,pv _ wp⟩
  exact c.left _ (f.2 _ nw _ _ _ _ _ _ _ _ (t.mono ps) (g.localize hw l (pv _ t.1)))

namespace LimitMap
variable (h : LimitMap Z ω γ U L X T j)
include h

theoremₛ paired (cp : Copies_d j p q)
    (d : M.mem δ γ) (v : Layer_d (pairs Z) ω δ V N) (k : Rd_entry_d V W j)
    (c : Slice_d p V s) (g : Slice_d q W t) :
    ∃ η R, Layer_d (pairs Z) ω η W R ∧
      (Floor_d (pairs Z) ω V s ↔ Floor_d (pairs Z) ω W t) := by
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  obtain ⟨η,R,F,_,w,l,read⟩ := h.part d v k cut
  apply Exists.intro η
  refine ⟨R,w,l.2.2.2 s t ⟨?_,?_⟩⟩
  · intro x xs
    obtain ⟨y,yq,e⟩ := cp.1 _ (c.left _ xs)
    have m := c.right _ xs
    exact ⟨y,(g _).mpr ⟨yq,(h.iso.member _ _ _ _ e k).mp m⟩,
      (read x y).mpr ⟨(cut _).mpr ⟨h.src e,m⟩,e⟩⟩
  intro y yt
  obtain ⟨x,xp,e⟩ := cp.2 _ (g.left _ yt)
  have m := (h.iso.member _ _ _ _ e k).mpr (g.right _ yt)
  exact ⟨x,(c _).mpr ⟨xp,m⟩,(read x y).mpr ⟨(cut _).mpr ⟨h.src e,m⟩,e⟩⟩

theoremₛ floors (cp : Copies_d j p q) :
    Floor_d (pairs Z) ω U p ↔ Floor_d (pairs Z) ω T q := by
  constructor
  · intro f
    apply floor_of_local Z h.hw
    intro b fb bq
    obtain ⟨a,r⟩ := copy_back Z h.iso (sub_comp bq (cp.right h.iso))
    obtain ⟨_,V,_,d,v,m,av⟩ := h.cover (r.finite_back Z h.hw h.iso fb)
      (sub_comp (r.left h.iso) h.sub)
    obtain ⟨W,k⟩ := h.map m
    obtain ⟨s,c⟩ := slice_ex Z p V
    obtain ⟨t,g⟩ := slice_ex Z q W
    obtain ⟨η,R,w,e⟩ := h.paired cp d v k c g
    refine ⟨η,W,R,t,w,?_,g,e.mp (f.slice h.hw v (v.grows h.layer h.hw d).1 c)⟩
    intro y yb
    obtain ⟨x,xa,u⟩ := r.2 _ yb
    exact (h.iso.member _ _ _ _ u k).mp (av _ xa)
  intro f
  apply floor_of_local Z h.hw
  intro a fa ap
  obtain ⟨δ,V,N,d,v,m,av⟩ := h.cover fa (sub_comp ap (sub_comp (cp.left h.iso) h.sub))
  obtain ⟨W,k⟩ := h.map m
  obtain ⟨s,c⟩ := slice_ex Z p V
  obtain ⟨t,g⟩ := slice_ex Z q W
  obtain ⟨_,_,w,e⟩ := h.paired cp d v k c g
  exact ⟨δ,V,N,s,v,av,c,e.mpr (f.slice h.hw w (h.tr _ (h.tar k)) g)⟩

end LimitMap

end InfinitaryCombinatorics.Jensen.Fine

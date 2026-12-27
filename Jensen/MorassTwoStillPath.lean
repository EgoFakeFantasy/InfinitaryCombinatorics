import MorassTwoTwinLabels

/-! # No critical record during a fixed stretch

Along an ancestor path coordinates are nondecreasing. If the endpoints
of an interval agree, every point in between has the same coordinate
and the same labels. An active right branch cannot occur there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

namespace Along
variable (line : Along Z D N U V H p)
include line

theoremₛ nondecreasing (ix : Rd_entry_d i x p) (jy : Rd_entry_d j y p)
    (ij : Le_d i j) : Le_d x y := by
  rcases ij with rfl|l
  · exact .inl (line.path.eq ix jy)
  obtain ⟨_,leg,xy⟩ := line.lift ix jy l
  obtain ⟨_,_,ci,xa⟩ := line.coordinate ix
  obtain ⟨_,_,cj,_⟩ := line.coordinate jy
  have jh := line.path.idx jy
  exact ((line.up.row jh cj).map ci leg).not_lower Z (line.up.ord (line.path.idx ix) ci)
    (line.up.ord jh cj) xa xy

theoremₛ between (ix : Rd_entry_d i x p) (kx : Rd_entry_d k x p)
    (ij : Le_d i j) (jk : Le_d j k) : Rd_entry_d j x p := by
  obtain ⟨_,jy⟩ := line.path.get (jk.inside line.ord (line.path.idx kx))
  have e := (line.nondecreasing jy kx jk).antisymm Z
    (line.low.ord.mem (line.inside ix)) (line.nondecreasing ix jy ij)
  exact e ▸ jy

theoremₛ stable (ix : Rd_entry_d i x p) (jx : Rd_entry_d j x p)
    (ij : Le_d i j) (l : Label_d D x u) : Coalesces_d D U p i u j u := by
  rcases ij with rfl|t
  · exact line.same ⟨_,ix,l⟩
  obtain ⟨_,m,xx⟩ := line.lift ix jx t
  obtain ⟨_,_,ci,xa⟩ := line.coordinate ix
  have old := line.up.old_levels line.low line.ord line.bound _ (line.path.idx jx)
    _ t _ _ _ _ _ ci m xa xa xx
  exact line.after ⟨_,_,_,ix,jx,m,xx,l,old.2.2.1 _ _ (.inl rfl) l⟩

end Along

theoremₛ GapRecord_d.moves (rec₀ : GapRecord_d D U V H p z i e u)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (jx : Rd_entry_d j x p)
    (suc : M.SuccessorOf j i) : False := by
  obtain ⟨k,kh,_,_,_,_,_,_,_,_,s,ci,ck,l,r,b,c,h,t,_⟩ := rec₀
  obtain rfl := Z.1.eq_of_same_members k j fun w => (s w).trans (suc w).symm
  obtain rfl := line.path.eq ix b
  obtain rfl := line.path.eq jx c
  obtain ⟨_,_,a,xm⟩ := line.coordinate ix
  obtain ⟨rfl,_⟩ := line.up.1.eq (line.path.idx ix) ci a
  have em := (line.up.row kh ck).map ci l
  rcases t with rfl|lt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) _ (em.level_eq (.inr xm) h r.2.2.1.1 ▸ xm)
  have t₀ := em.2.1.2.1 _ _ _ _ lt (.inr xm) r.2.2.1.1 h
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((line.up.ord (line.path.idx ix) ci).transitive _ xm _ t₀)

theoremₛ GapRecord_d.outside (rec₀ : GapRecord_d D U V H p z t e u)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (kx : Rd_entry_d k x p)
    (it : Le_d i t) (tk : M.mem t k) : False := by
  obtain ⟨j,jh,_,_,_,_,_,_,_,_,suc,_⟩ := id rec₀
  have jk := Le_d.succ_le Z suc (line.ord.mem jh) (line.ord.mem (line.path.idx kx)) tk
  have ij := it.inside (line.ord.mem jh) suc.predecessor_mem
  exact rec₀.moves line (line.between ix kx it (.inr tk))
    (line.between ix kx (.inr ij) jk) suc

theoremₛ GapRecord_d.at_last (rec₀ : GapRecord_d D U V H p z t e u)
    (line : Along Z D N U V H p) (ix : Rd_entry_d i x p) (kx : Rd_entry_d k x p)
    (suc : M.SuccessorOf j k) (it : Le_d i t) (tj : M.mem t j) : t = k := by
  rcases (Le_d.pred Z suc).mp tj with eq|lt
  · exact eq
  exact (rec₀.outside line ix kx it lt).elim

end InfinitaryCombinatorics.Jensen.MorassTwo

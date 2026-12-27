import MorassTwoBranchLaw

/-! # Pasting the pullbacks of the two marks

The first rule composes the marks, keeping the prescribed comparison
fixed. The second identifies the exact obstruction to simply composing a
mark with a horizontal leg. It detects missing source points.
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

theoremₛ MarkPullback_d.paste (c : MarkPullback_d t f g d) (h : MarkPullback_d d e r n)
    (af : Arrow_d a x f) (ag : Arrow_d b y g) (ad : Arrow_d x y d)
    (ae : Arrow_d x z e) (ar : Arrow_d y w r) (ap : Arrow_d a z p)
    (aq : Arrow_d b w q) (fe : Product_d f e p) (gr : Product_d g r q) :
    MarkPullback_d t p q n := by
  constructor
  · intro _ _ _ _ iu ij uv
    obtain ⟨_,ix,xu⟩ := fe.middle af.fn ae.fn ap.fn iu
    obtain ⟨_,xy⟩ := ad.get (ae.fn.bound_l xu).1
    exact gr _ _ _ (c.1 _ _ _ _ ix ij xy) (h.1 _ _ _ _ xu xy uv)
  intro _ _ _ uv jv
  obtain ⟨_,jy,yv⟩ := gr.middle ag.fn ar.fn aq.fn jv
  obtain ⟨_,xu,xy⟩ := h.2 _ _ _ uv yv
  obtain ⟨_,ix,ij⟩ := c.2 _ _ _ xy jy
  exact ⟨_,fe _ _ _ ix xu,ij⟩

theoremₛ mark_triangle_iff (Z : M.Models ZF) (ox : M.IsOrdinal x)
    (am : Arrow_d a b m) (af : Arrow_d b x f) (ae : Arrow_d x z e)
    (ap : Arrow_d a x p) (aq : Arrow_d b z q)
    (mf : Product_d m f p) (fe : Product_d f e q) :
    MarkPullback_d m p q e ↔ ∀ j, M.mem j b → ∃ i, Rd_entry_d i j m := by
  constructor
  · intro h j jb
    obtain ⟨_,jx⟩ := af.get jb
    obtain ⟨_,xz⟩ := ae.get (af.fn.bound_l jx).2
    obtain ⟨_,_,ij⟩ := h.2 _ _ _ xz (fe _ _ _ jx xz)
    exact ⟨_,ij⟩
  intro onto
  constructor
  · intro _ _ _ _ iu ij uv
    obtain ⟨_,ik,ku⟩ := mf.middle am.fn af.fn ap.fn iu
    obtain rfl := am.eq ik ij
    exact fe _ _ _ ku uv
  intro u j v uv jv
  obtain ⟨_,jx,xv⟩ := fe.middle af.fn ae.fn aq.fn jv
  obtain rfl := ae.inj Z ox uv xv
  obtain ⟨i,ij⟩ := onto _ (af.fn.bound_l jx).1
  exact ⟨i,mf _ _ _ ij jx,ij⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

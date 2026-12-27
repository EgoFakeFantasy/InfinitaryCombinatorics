import MorassTwoPush
import MorassTwoPivotLaw

/-! # The bottom row chooses the next lower pivot

An upper split at zero can be lifted from any one specified point
of the old last lower row. Preservation of critical points forces
that very point to be the pivot of the first new horizontal fork.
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


theoremₛ Tower_d.bottom (src : Tower_d (pairs Z) κ D N U H j a)
    (base : Base Z ω κ) : ∃ e, M.mem e a ∧ ∀ x, ¬ M.mem x e := by
  obtain ⟨_,c⟩ := src.2.2.2.2.2.2.2.1
  obtain ⟨e,ea,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    (src.2.2.2.2.2.2.1.2 _ src.2.2.2.2.2.1.predecessor_mem _ _ c).2.1
  exact ⟨e,ea,fun _ xe => min _ ((base.ord.mem src.1).transitive _ ea _ xe) xe⟩

theoremₛ bottom_label (st : Stage Z D N) (en : M.mem e N) (zero : ∀ t, ¬ M.mem t e)
    (lab : Label_d D e x) : x = e := by
  obtain ⟨_,_,ce,xu⟩ := lab
  obtain ⟨r,z,s⟩ := (st.row en ce).2.2.1 zero
  have re : r = e := Z.1.eq_of_same_members _ _
    fun y => ⟨fun h => (z y h).elim,fun h => (zero y h).elim⟩
  rcases pred_cases Z s xu with h|h
  · exact h.trans re
  exact (z _ h).elim

theoremₛ bottom_critical (st : Stage Z D N) (an' : M.mem a N)
    (ea : M.mem e a) (zero : ∀ t, ¬ M.mem t e) : Critical_d D e e := by
  have en := st.down an' ea
  obtain ⟨u,A,c⟩ := st.cell en
  obtain ⟨r,or',s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (st.ord.mem en)
  have rn := (Le_d.succ_le Z s or' (st.ord.mem an') ea).inside st.ord an'
  obtain ⟨p,ep,g,b,m,h,q,k⟩ := split_index st rn s c
  obtain rfl := bottom_label st en zero (show Label_d D e p from ⟨_,_,c,ep⟩)
  exact ⟨_,_,_,_,_,s,c,ep,m,h,q,k⟩

theoremₛ bottom_map (st : Stage Z D N) (an' : M.mem a N)
    (ea : M.mem e a) (zero : ∀ t, ¬ M.mem t e) (lab : Label_d D a p) :
    ∃ f, Map_d D e a f ∧ Rd_entry_d e p f := by
  obtain ⟨x,f,m,t⟩ := st.reaches an' _ ea _ lab
  obtain rfl := bottom_label st (st.down an' ea) zero (st.bounds an' m t).1
  exact ⟨_,m,t⟩

theoremₛ RightExtension_d.pivot_at (ext : RightExtension_d (pairs Z) κ D N e a f b K E m)
    (zero : ∀ t, ¬ M.mem t e) (ep : Rd_entry_d e p f) :
    Critical_d E a p := by
  obtain ⟨ab,_,kb,ok,diag,_,_,_,em,right,first⟩ := ext
  have st : Stage Z E K := ⟨ok,diag⟩
  have crit := bottom_critical st (st.down kb.predecessor_mem ab) right.1 zero
  exact em.2.1.2.2.2 _ _ _ _ right.1 crit right.2.2.1.1 (first _ _ crit.label ep)

end InfinitaryCombinatorics.Jensen.MorassTwo

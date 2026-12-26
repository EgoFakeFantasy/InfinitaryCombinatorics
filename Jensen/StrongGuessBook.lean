import StrongGuessSlots
import YesMetaZFC.SetTheory.Card.PowerFunction
import YesMetaZFC.SetTheory.Card.Cofinality.RangeBound

/-! # Coding arrays by ordinals below the height

Write B for κ × (κ × κ). From 2^κ = θ we get an internal
injection of the set of functions B → θ into θ. Only words
in the range of this injection have readings, and every
reading at a fixed coordinate is unique.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


open InfinitaryCombinatorics.Jensen.Morass (smaller)

structure Book (Z : M.Models ZF) (κ θ B Q : M.Domain) : Prop where
  box : Box κ κ κ B
  small : M.CardinalLessOrEqual (pairs Z) B κ
  space : ∃ X, M.IsFunctionSpace (pairs Z) X B θ ∧ M.IsSetInjectionFromTo (pairs Z) Q X θ

theoremₛ book_exists (ctx : Context Z ω κ θ)
    (pow : M.IsPowerSetOf P κ) (ch : M.Equinumerous (pairs Z) P θ) :
    ∃ B Q, Book Z κ θ B Q := by
  let I := pairs Z
  obtainₛ A, a := ⟪κ × κ⟫ using I
  obtainₛ B, b := ⟪κ × A⟫ using I
  have id := ZF.exists_inclusionInjection Z I (show M.MemberSubset κ κ from fun _ m => m)
  have ac := ZF.infinite_product_l I Z ctx.hw ctx.inf id id a
  have bc := ZF.infinite_product_l I Z ctx.hw ctx.inf id ac b
  obtainₛ X, x := ⟪B ⟶ θ⟫ using I
  obtainₛ Y, y := ⟪B ⟶ P⟫ using I
  have yp := ZF.power_function_bound_l I Z ctx.hw ctx.inf bc pow y
  obtain ⟨f,g⟩ := ZF.equinumerous_functionSpace Z I x y
    (Structure.Equinumerous.refl Z I B) (ch.symm Z I)
  obtain ⟨r,t⟩ := ch
  obtain ⟨Q,inj⟩ := smaller Z (smaller Z ⟨f,g.1⟩ yp) ⟨r,t.1⟩
  exact ⟨B,Q,box_of_products a b,bc,X,x,inj⟩

set_predicate Word_d / wordGuess_m (Q w j t i v) in M :=
  ⟪∃ g a, rd_entry0_sat_l(g,w,Q) ∧ rd_triple0_sat_l(a,j,t,i) ∧ rd_entry0_sat_l(a,v,g)⟫

theoremₛ Book.unique (book : Book Z κ θ B Q) (v₁ : Word_d Q w j t i x)
    (v₂ : Word_d Q w j t i y) : x = y := by
  obtain ⟨X,space,inj⟩ := book.space
  obtain ⟨g,a,e,p,s⟩ := v₁
  obtain ⟨h,b,d,q,u⟩ := v₂
  obtain rfl := inj.2 _ _ _ e d
  obtain rfl := pn_triple_unique_l Z.1 p q
  exact ((space _).mp (inj.1.input_mem_of_pairMember e)).1.2 _ _ _ s u

theoremₛ Book.encode (book : Book Z κ θ B Q) (ctx : Context Z ω κ θ)
    (fn : M.IsSetFunctionFromTo (pairs Z) g B θ) :
    ∃ w y, M.mem y θ ∧ M.mem w y ∧ ∀ a j t i v,
      Rd_triple_d a j t i → Rd_entry_d a v g → M.mem v y ∧ Word_d Q w j t i v := by
  obtain ⟨X,space,inj⟩ := book.space
  obtain ⟨w,m,e⟩ := inj.1.2.2 g ((space g).mpr fn)
  obtain ⟨b,k,u⟩ := ZF.ord_range_bound_l (pairs Z) Z ctx.top.reg ctx.kt book.small fn
  obtain ⟨y,l,s,d⟩ := club_above_two Z ctx.ht.1 (oc_self_club_l ctx.top.lim) m k
  exact ⟨w,y,l,s,fun a _ _ _ _ p h =>
    ⟨(ctx.ht.1.mem l).transitive _ d _ (u.output_mem_of_pairMember h),g,a,e,p,h⟩⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing

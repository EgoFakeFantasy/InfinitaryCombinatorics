import MorassTwoMarkExtension

/-! # The marked square and its gap condition

The square commutes on the common source. Each unmarked
position is required to land after every earlier physical
label and before its upper anchor, when one exists.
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

set_predicate CleanMarks_d / morassTwoCleanMarks_m (u β w m f t g) in M :=
  ⟪Arrow_d(β,w,g) ∧
    (∀ i x z y, rd_entry0_sat_l(i,x,f) → rd_entry0_sat_l(i,z,t) →
      rd_entry0_sat_l(x,y,m) → rd_entry0_sat_l(z,y,g)) ∧
    ∀ z y x, rd_entry0_sat_l(z,y,g) → MarkCut_d(u,f,t,z,x) → GapRoom_d(m,x,y)⟫

set_predicate PlacedMarks_d / morassTwoPlacedMarks_m (u β w α m f t g) in M :=
  ⟪CleanMarks_d(u,β,w,m,f,t,g) ∧
    ∀ z y x, rd_entry0_sat_l(z,y,g) → MarkCut_d(u,f,t,z,x) → SlotValue_d(w,α,m,x,z,y)⟫

theoremₛ Placing.place (ctx : Placing Z σ u β f t w α m) :
    ∃ g, PlacedMarks_d u β w α m f t g := by
  let I := pairs Z
  obtainₛ g, fn, read :=
    ⟪z ∈ β ↦ y ∈ w | ChosenMark_d(u,w,α,m,f,t,z,y)⟫ using I
  case total => exact fun _ => ctx.pick
  case unique => exact fun _ h _ _ => ctx.single h
  case bound => exact fun _ _ _ => ctx.value_mem
  have at_cut : ∀ z y x, Rd_entry_d z y g → MarkCut_d u f t z x → SlotValue_d w α m x z y := by
    intro z y x zy p
    obtain ⟨zb,d⟩ := (read _ _).mp zy
    rcases d with ⟨_,_,_,e,_⟩|⟨_,q,h⟩
    · exact (p.1 _ e).elim
    obtain rfl := ctx.unique p q zb
    exact h
  refine ⟨g,⟨⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_,
    fun _ _ _ e p => (at_cut _ _ _ e p).room⟩,at_cut⟩
  · intro _ _ _ _ e h
    obtain ⟨a,b⟩ := (read _ _).mp e
    obtain ⟨c,d⟩ := (read _ _).mp h
    exact ctx.order a c b d
  exact fun _ _ _ _ e h l => (read _ _).mpr
    ⟨(ctx.new.fn.bound_l h).2,.inl ⟨_,_,e,h,l⟩⟩

theoremₛ MarkSpan.required (ctx : MarkSpan Z σ u β f t)
    (a : Arrow_d u w m) (p : CleanMarks_d u β w m f t g) : FitsMarks_d m f t := by
  rintro i x ix ⟨b,ib,z,zb,prior⟩
  have cut := ctx.before ix ib zb prior
  obtain ⟨y,e⟩ := p.1.get (ctx.ob.transitive _ (ctx.new.fn.bound_l ib).2 _ zb)
  obtain ⟨d,h⟩ := a.get (ctx.old.fn.bound_l ix).2
  have r := p.2.2 _ _ _ e cut
  exact ⟨d,h,y,r.2 _ h,r.1⟩

theoremₛ MarkSpan.clean_iff (ctx : MarkSpan Z σ u β f t) (ow : M.IsOrdinal w)
    (ba : M.MemberSubset β α) (p : Roomy_d u w α m) :
    FitsMarks_d m f t ↔ ∃ g, CleanMarks_d u β w m f t g := by
  refine ⟨fun h => ?_,fun ⟨_,e⟩ => ctx.required p.1 e⟩
  obtain ⟨_,e⟩ := Placing.place (show Placing Z σ u β f t w α m from ⟨ctx,ow,ba,p,h⟩)
  exact ⟨_,e.1⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

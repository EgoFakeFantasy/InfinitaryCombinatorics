import MorassTwoColumnOrder
import MorassDescent
import MorassHullBound

/-! # A common stage for a countable sequence of strict comparisons

Only an internal cofinality bound is needed. Every adjacent pair
has a comparison stage, and uniformization and boundedness put the
whole descent in one old ordinal. The omega sequence is internal
even for nonstandard models.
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


set_predicate BoundedOmega_d / morassTwoBoundedOmega_m (ω H) in M :=
  ⟪∀ F, fn0_sat_l(ω,H,F) → ∃ i ∈ H, ∀ n j, rd_entry0_sat_l(n,j,F) → j ∈ i⟫

theoremₛ bounded_omega (base : Base Z ω κ) : BoundedOmega_d ω κ := by
  let I := pairs Z
  intro F t
  have f := fn0_function_l (ZF.modelsKP Z) t
  obtainₛ X, ran := ⟪ranₛ(F)⟫ using I
  have fn : M.IsSetFunctionFromTo I F ω X := ⟨f.1,f.2.1,fun x m =>
    (f.2.2 _ m).imp fun _ e => ⟨(ran _).mpr ⟨x,e.2⟩,e.2⟩⟩
  have onto : M.IsSetSurjectiveOnto I F ω X := fun _ m =>
    ((ran _).mp m).imp fun _ e => ⟨fn.input_mem_of_pairMember e,e⟩
  obtain ⟨i,ik,b⟩ := base.bounded
    ((few_mem Z base.wk).subsize (ZFC.surjection_bound_l I base.choice fn onto))
  exact ⟨i,ik,fun n j nj => b j (t.bound_l nj).2 ((ran _).mpr ⟨n,nj⟩)⟩

structure ColumnDescent (Z : M.Models ZF) (D N U V H p ω F X : M.Domain) : Prop
    extends Along Z D N U V H p where
  hw : M.IsOmega ω
  col : ∀ {r}, M.mem r X → Column_d D U p r
  fn : Fn0_d ω X F
  step : ∀ {n m r s}, M.SuccessorOf m n → Rd_entry_d n r F → Rd_entry_d m s F →
    ColumnLt_d s r

namespace ColumnDescent
variable (ctx : ColumnDescent Z D N U V H p ω F X)
include ctx

theoremₛ some_stage (nw : M.mem n ω) : ∃ i, M.mem i H ∧ Falling_d F n i := by
  obtain ⟨_,succ,mw⟩ := ctx.hw.1.2 _ nw
  obtain ⟨_,_,nr⟩ := ctx.fn.2.1 _ nw
  obtain ⟨_,a,ms⟩ := ctx.fn.2.1 _ mw
  obtain ⟨i,u,v,r,s,l⟩ := ctx.step succ nr ms
  exact ⟨i,ctx.site_idx ((ctx.col a).site r),_,_,_,v,u,succ,nr,ms,s,r,l⟩

theoremₛ later_stage (h : Falling_d F n i) (ij : M.mem i j) (jh : M.mem j H) :
    Falling_d F n j := by
  obtain ⟨_,_,_,_,_,s,a,b,r,t,l⟩ := h
  have q := ctx.col (ctx.fn.bound_l a).2
  have q' := ctx.col (ctx.fn.bound_l b).2
  obtain ⟨u,m⟩ := ctx.later q r ij jh
  obtain ⟨v,k⟩ := ctx.later q' t ij jh
  exact ⟨_,_,_,u,v,s,a,b,m,k,ctx.strict_tail q' q t r l ij k m⟩

theoremₛ common (choice : M.Models ZFC) (bound : BoundedOmega_d ω H) :
    ∃ i, M.mem i H ∧ ∀ n, M.mem n ω → Falling_d F n i := by
  let I := pairs Z
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := {code := closedₛ falling_m (.bound 2) (.bound 1) .newest}
  have read n i : φ.denote ρ n i ↔ Falling_d F n i :=
    readₛ falling_sat_l Z.1 ..
  obtain ⟨G,g,sel⟩ := ZFC.uniformize_formula_l I choice φ ρ (X := ω) (Y := H) (by
    intro n nw
    obtain ⟨i,ih,h⟩ := ctx.some_stage nw
    exact ⟨i,ih,(read _ _).mpr h⟩)
  obtain ⟨i,ih,t⟩ := bound _ (fn0_of_function_l (ZF.modelsKP Z) g)
  refine ⟨i,ih,?_⟩
  intro n nw
  obtain ⟨_,_,e⟩ := g.2.2 _ nw
  exact ctx.later_stage ((read _ _).mp (sel _ _ e)) (t _ _ e) ih

theoremₛ impossible (choice : M.Models ZFC) (bound : BoundedOmega_d ω H) : False := by
  obtain ⟨i,_,s⟩ := ctx.common choice bound
  obtain ⟨W,labels⟩ := path_bound Z D
  obtainₛ A, read := ⟪u ∈ W | ∃ n r, rd_entry0_sat_l(n,r,F) ∧ rd_entry0_sat_l(i,u,r)⟫
  have add {n r u} (nr : Rd_entry_d n r F) (t : Rd_entry_d i u r) : M.mem u A := by
    obtain ⟨_,_,l⟩ := (ctx.col (ctx.fn.bound_l nr).2).site t
    exact (read _).mpr ⟨labels _ _ l,n,r,nr,t⟩
  obtain ⟨_,_,nw⟩ := ctx.hw.1.1
  obtain ⟨_,_,_,_,_,_,nr,_,iu,_,_⟩ := s _ nw
  obtain ⟨_,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,add nr iu⟩
  obtain ⟨_,n,_,e,t⟩ := (read _).mp m
  obtain ⟨_,_,_,_,_,_,a,b,x,y,l⟩ := s n (ctx.fn.bound_l e).1
  obtain rfl := Transitions.value_unique ctx.fn e a
  obtain rfl := ctx.value (ctx.col (ctx.fn.bound_l e).2) t x
  exact min _ (add b y) l

end ColumnDescent

theoremₛ Along.minimum (ctx : Along Z D N U V H p) (choice : M.Models ZFC)
    (hw : M.IsOmega ω) (bound : BoundedOmega_d ω H) : ColumnMin_d D U p := by
  let I := pairs Z
  intro X col ne
  obtainₛ R, _rel, read := ⟪r, s ∈ X | ColumnLt_d(s,r)⟫ using I
  apply Classical.byContradiction
  intro bad
  have serial r (m : M.mem r X) : ∃ s, M.mem s X ∧ Rd_entry_d r s R := by
    apply Classical.byContradiction
    intro h
    exact bad ⟨r,m,fun s n l => h ⟨s,n,(read _ _).mpr ⟨m,n,l⟩⟩⟩
  obtain ⟨_,m⟩ := ne
  obtain ⟨F,f,_,step⟩ := ZFC.dependent_choice_l I choice hw m (R := R) serial
  have a₀ : ColumnDescent Z D N U V H p ω F X :=
    ⟨ctx,hw,fun {_} => col _,fn0_of_function_l (ZF.modelsKP Z) f,
      fun {_ _ _ _} s a b => ((read _ _).mp (step _ _ _ _ s a b)).2.2⟩
  exact a₀.impossible choice bound

end InfinitaryCombinatorics.Jensen.MorassTwo

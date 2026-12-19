import MorassTerminalHulls

/-! # The comparison map of two nested terminal hulls

On the collapsed levels the graph is computed by lifting a point
to the smaller hull and collapsing it in the larger hull. The same
description also gives the composition law for three hulls.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Coordinate_d / coordinate_m (j k a b) in M :=
  ⟪∃ x, rd_entry0_sat_l(x,a,j) ∧ rd_entry0_sat_l(x,b,k)⟫

set_predicate Comparison_d / comparison_m (V W j k f) in M :=
  ⟪fn0_sat_l(V,W,f) ∧ ∀ a b, rd_entry0_sat_l(a,b,f) ↔ Coordinate_d(j,k,a,b)⟫

theoremₛ comparison_ex (Z : M.Models ZF) (a : Mc_iso_d X V j)
    (b : Mc_iso_d Y W k) (xy : M.MemberSubset X Y) :
    ∃ f, Comparison_d V W j k f := by
  let I := pairs Z
  obtainₛ f, fn, val := ⟪u ∈ V ↦ v ∈ W | Coordinate_d(j,k,u,v)⟫ using I
  case total =>
    intro u m
    obtain ⟨x,xu⟩ := a.onto _ m
    obtain ⟨v,_,xv⟩ := b.function.2.1 _ (xy x (a.function.bound_l xu).1)
    exact ⟨v,x,xu,xv⟩
  case unique =>
    rintro u _ v w ⟨x,xu,xv⟩ ⟨y,yu,yw⟩
    obtain rfl := a.injective _ _ _ xu yu
    exact Transitions.value_unique b.function xv yw
  case bound =>
    rintro _ _ _ ⟨_,_,d⟩
    exact (b.function.bound_l d).2
  refine ⟨f,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩
  intro u v
  refine (val u v).trans ⟨And.right,fun c => ⟨?_,c⟩⟩
  obtain ⟨_,m,_⟩ := c
  exact (a.function.bound_l m).2

theoremₛ Comparison_d.product (c : Comparison_d V W j k f)
    (a : Mc_iso_d X V j) : Product_d j f k := by
  intro x u v m n
  obtain ⟨y,e,g⟩ := (c.2 u v).mp n
  exact a.injective _ _ _ e m ▸ g

theoremₛ Comparison_d.compose (c : Comparison_d V W j k f)
    (d : Comparison_d W T k l g) (e : Comparison_d V T j l r)
    (b : Mc_iso_d Y W k) : Product_d f g r := by
  intro u v w m n
  obtain ⟨x,a,t⟩ := (c.2 _ _).mp m
  obtain ⟨y,p,q⟩ := (d.2 _ _).mp n
  obtain rfl := b.injective _ _ _ t p
  exact (e.2 _ _).mpr ⟨_,a,q⟩

theoremₛ Comparison_d.preserves (c : Comparison_d V W j k f)
    (a : Mc_iso_d X V j) (b : Mc_iso_d Y W k)
    (src : Respects_d j L N) (dst : Respects_d k L R) :
    Respects_d f N R ∧ ∀ x y u v, Rd_entry_d x u f → Rd_entry_d y v f →
      (x = y ↔ u = v) ∧ (M.mem x y ↔ M.mem u v) := by
  constructor
  · intro x y u v m n
    obtain ⟨_,p,q⟩ := (c.2 _ _).mp m
    obtain ⟨_,s,t⟩ := (c.2 _ _).mp n
    exact (src _ _ _ _ p s).symm.trans (dst _ _ _ _ q t)
  intro x y u v m n
  obtain ⟨_,p,q⟩ := (c.2 _ _).mp m
  obtain ⟨_,s,t⟩ := (c.2 _ _).mp n
  refine ⟨⟨?_,?_⟩,(a.member _ _ _ _ p s).symm.trans (b.member _ _ _ _ q t)⟩
  · rintro rfl
    exact Transitions.value_unique c.1 m n
  rintro rfl
  obtain rfl := b.injective _ _ _ q t
  exact Transitions.value_unique a.function p s

end InfinitaryCombinatorics.Jensen.Morass

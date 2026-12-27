import MorassTwoSliceSquares

/-! # Cartesian maps of continuous ordinal diagrams

A single internal function gives the embedding at every site. Each
comparison square reflects intersections, including comparisons with the
terminal site. Restriction of an embedding to equal rank cuts supplies
the entries and determines them uniquely.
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

set_predicate PlanView_d / morassTwoPlanView_m (B C Γ J) in M :=
  ⟪(∃ Y, fn0_sat_l(Γ,Y,J)) ∧
    (∀ i ∈ Γ, ∀ a A b E t, Cell_d(B,i,a,A) → Cell_d(C,i,b,E) →
      rd_entry0_sat_l(i,t,J) → Arrow_d(a,b,t)) ∧
    ∀ j ∈ Γ, ∀ i h k t n, Map_d(B,i,j,h) → Map_d(C,i,j,k) →
      rd_entry0_sat_l(i,t,J) → rd_entry0_sat_l(j,n,J) → MarkPullback_d(h,t,n,k)⟫

set_predicate SliceViewEntry_d / morassTwoSliceViewEntry_m (δ γ r s m i t) in M :=
  ⟪∃ X a f Y b g, RankSlice_d(δ,r,i,X,a,f) ∧ RankSlice_d(γ,s,i,Y,b,g) ∧
    SliceRestriction_d(a,b,f,g,m,t)⟫

theoremₛ SliceViewEntry_d.read (t₀ : SliceViewEntry_d δ γ r s m i t)
    (Z : M.Models ZF) (p : RankSlice_d δ r i X a f) (q : RankSlice_d γ s i Y b g) :
    SliceRestriction_d a b f g m t := by
  obtain ⟨_,_,_,_,_,_,e,d,h⟩ := t₀
  obtain ⟨rfl,rfl,rfl⟩ := e.unique Z p
  obtain ⟨rfl,rfl,rfl⟩ := d.unique Z q
  exact h

theoremₛ SliceViewEntry_d.unique (t₀ : SliceViewEntry_d δ γ r s m i t)
    (Z : M.Models ZF) (t₁ : SliceViewEntry_d δ γ r s m i n) : t = n := by
  obtain ⟨_,_,_,_,_,_,p,q,v⟩ := t₀
  exact v.unique Z (t₁.read Z p q)

theoremₛ SliceTable.view (src : SliceTable Z δ r Γ B) (dst : SliceTable Z γ s Γ C)
    (am : Arrow_d δ γ m) (u : Fn0_d δ κ r) (v : Fn0_d γ κ s) (mul : Product_d m s r)
    (kg : M.mem κ Γ) : ∃ J, PlanView_d B C Γ J ∧ Rd_entry_d κ m J := by
  let I := pairs Z
  obtainₛ W, _range, J, fn, read := ⟪i ∈ Γ ↦ t | SliceViewEntry_d(δ,γ,r,s,m,i,t)⟫ using I
  case total =>
    intro i _
    obtain ⟨_,_,_,p⟩ := RankSlice_d.make Z src.od r i
    obtain ⟨_,_,_,q⟩ := RankSlice_d.make Z dst.od s i
    obtain ⟨_,e⟩ := SliceRestriction_d.make Z p q am u v mul
    exact ⟨_,_,_,_,_,_,_,p,q,e⟩
  case unique => exact fun _ _ _ _ a => a.unique Z
  refine ⟨J,⟨⟨W,fn0_of_function_l (ZF.modelsKP Z) fn⟩,?_,?_⟩,?_⟩
  · intro _ ig _ _ _ _ _ a b e
    obtain ⟨_,_,p⟩ := (src.read _ ig _ _ a).1
    obtain ⟨_,_,q⟩ := (dst.read _ ig _ _ b).1
    exact (((read _ _).mp e).2.read Z p q).1
  · intro _ jg _ _ _ _ _ h k e d
    obtain ⟨_,_,_,_,_,_,_,p,q,x⟩ := (read _ _).mp e
    obtain ⟨_,_,_,_,_,_,_,p',q',y⟩ := (read _ _).mp d
    exact SliceRestriction_d.square p q q' am u v mul x y
      (((src.maps jg h.1).mp h).read Z p p') (((dst.maps jg k.1).mp k).read Z q q')
  obtain ⟨_,p⟩ := RankSlice_d.all Z src.od u
  obtain ⟨_,q⟩ := RankSlice_d.all Z dst.od v
  obtain ⟨_,_,e⟩ := (fn0_of_function_l (ZF.modelsKP Z) fn).2.1 _ kg
  exact SliceRestriction_d.last Z p q am (((read _ _).mp e).2.read Z p q) ▸ e

end InfinitaryCombinatorics.Jensen.MorassTwo

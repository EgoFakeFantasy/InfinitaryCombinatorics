import MorassTwoGapAccumulation

/-! # Restricting the column test to a set of gap values

For each target point one terminal arrow through it suffices.
Only upper limits of the resulting jump values have to be tested.
The upper limit convention includes a jump value itself.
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

set_predicate GapCover_d / morassTwoGapCover_m (V H θ T) in M :=
  ⟪∀ z ∈ θ, ∃ j f x, Map_d(V,j,H,f) ∧ rd_entry0_sat_l(x,z,f) ∧
    ∀ d y, rd_entry0_sat_l(d,y,f) → ArrowGap_d(f,d) → y ∈ T⟫

set_predicate Approached_d / morassTwoApproached_m (T z) in M :=
  ⟪(∃ w, w ∈ z) ∧ ∀ w ∈ z, ∃ y ∈ T, w ∈ y ∧ Le_d(y,z)⟫

set_predicate SparseMin_d / morassTwoSparseMin_m (D U V H θ T) in M :=
  ⟪∀ z ∈ θ, Approached_d(T,z) → ∀ p, Ancestors_d(V,H,z,p) → ColumnMin_d(D,U,p)⟫

theoremₛ Exposed_d.approached (r : Exposed_d V H z) (cov : GapCover_d V H θ T)
    (zt : M.mem z θ) : Approached_d T z := by
  obtain ⟨_,_,_,m,xz,inT⟩ := cov _ zt
  refine ⟨r.1,?_⟩
  intro w wz
  obtain ⟨_,_,dy,g,wy,yz⟩ := r.2 _ _ _ m xz w wz
  exact ⟨_,inT _ _ dy g,wy,yz⟩

theoremₛ Approached_d.only (h : Approached_d T z) (Z : M.Models ZF)
    (one : ∀ y, M.mem y T → y = e) : z = e := by
  obtain ⟨_,wz⟩ := h.1
  obtain ⟨_,m,_,yz⟩ := h.2 _ wz
  obtain rfl := one _ m
  rcases yz with e'|l
  · exact e'.symm
  obtain ⟨_,a,b,_⟩ := h.2 _ l
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((one _ a) ▸ b)).elim

theoremₛ LimitProjection.sparse_iff (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (cov : GapCover_d V H θ T) :
    AllMin_d D U V H θ ↔ SparseMin_d D U V H θ T := by
  refine ⟨fun h z zt _ => h z zt,fun test => (ctx.exposed_iff ln).mpr ?_⟩
  intro z zt h p a
  exact (test _ zt (h.approached cov zt) p a).jumps (ctx.along a)

end InfinitaryCombinatorics.Jensen.MorassTwo

import FineGeneration

/-! # Reflecting bounded hulls before an active instruction

An earlier cut in a collapse comes from the predecessor set of
one instruction whose support is already present. Include that
support in the finite request. A directed union then keeps the
answer without any continuity assumption on the well-order of
instructions. The empty cut accounts for smaller carriers.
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

set_predicate RequestedCut_d / requestedCut_m (W s r q) in M :=
  ⟪Formula.satisfies_isEmpty_iff(r) ∨
    ∃ e ∈ s, On_d(e,q) ∧ Pred_d(W,s,e,r)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ReflectedBounds_d / reflectedBounds_m (ω B W s β X) in M using I :=
  ⟪∀ q, Finite_d(ω,q) → Incl_d(q,X) → ∀ z ∈ β, z ∈ X →
    ∀ r, RequestedCut_d(W,s,r,q) → ∃ b ∈ β, z ∈ b ∧ b ∈ X ∧ Fix_d(B,r,β,q,b)⟫

theoremₛ ReflectedBounds_d.directed (Z : M.Models ZF) (hw : M.IsOmega ω)
    (dir : Directed_d A) (cov : Fine.Covered_d A X)
    (sub : ∀ Y, M.mem Y A → M.MemberSubset Y X)
    (all : ∀ Y, M.mem Y A → ReflectedBounds_d (pairs Z) ω B W s β Y) :
    ReflectedBounds_d (pairs Z) ω B W s β X := by
  intro q fin qx z zb zx r req
  obtainₛ p, add := ⟪q ∪ {z}⟫
  have px : M.MemberSubset p X := fun t m =>
    ((add _).mp m).elim (qx t) (fun e => e.symm ▸ zx)
  obtain ⟨Y,ya,py⟩ := dir.compact Z hw (ZF.finite_insert_l (pairs Z) Z hw fin add)
    (fun t m => cov _ (px t m))
  obtain ⟨b,bb,l,mem,k⟩ := all _ ya q fin
    (fun t m => py _ ((add _).mpr (.inl m))) z zb (py _ ((add _).mpr (.inr rfl))) r req
  exact ⟨b,bb,l,sub _ ya _ mem,k⟩

theoremₛ ReflectedBounds_d.before (ctx : ReflectedBounds_d (pairs Z) ω B W s β X)
    (basis : Basis Z ω U B W s) (es : M.mem e s) (hit : On_d e X)
    (pred : Pred_d W s e r) (fin : Finite_d (pairs Z) ω q) (qx : M.MemberSubset q X)
    (zb : M.mem z β) (zx : M.mem z X) :
    ∃ b, M.mem b β ∧ M.mem z b ∧ M.mem b X ∧ Fix_d B r β q b := by
  obtain ⟨a,c,k,ax⟩ := hit
  have fa := (basis.top.read es k).2.2.1
  obtainₛ p, un := ⟪q ∪ a⟫
  have qp : M.MemberSubset q p := fun t m => (un t).mpr (.inl m)
  have ap : M.MemberSubset a p := fun t m => (un t).mpr (.inr m)
  have px : M.MemberSubset p X := fun t m => ((un _).mp m).elim (qx t) (ax t)
  obtain ⟨b,bb,l,bx,f⟩ := ctx _ (ZF.finite_union_l (pairs Z) Z basis.hw fin fa un) px
    z zb zx r (.inr ⟨e,es,⟨a,c,k,ap⟩,pred⟩)
  exact ⟨b,bb,l,bx,f.shrink (sub_id _) qp⟩

end InfinitaryCombinatorics.Jensen.Morass

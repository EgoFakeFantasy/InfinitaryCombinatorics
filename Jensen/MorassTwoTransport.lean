import MorassTwoPauses
import MorassLimitStep
import MorassCanopy

/-! # Transport on a cofinal set of lower rows

S marks rows of D. The auxiliary registry R chooses arrows between
marks. The diagrams need not select arrows at unmarked intermediate
rows. We use the usual graph and product relations for both tables.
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

set_predicate Transport_d / morassTwoTransport_m (D θ S R) in M :=
  ⟪Formula.satisfies_isLimitOrdinal_iff(θ) ∧ Diagram_d(D,θ) ∧
    (∀ i ∈ S, i ∈ θ) ∧ (∀ l ∈ θ, ∃ i ∈ S, l ∈ i) ∧
    (∀ i ∈ S, ∀ j ∈ S, i ∈ j → ∃ f, Map_d(R,i,j,f)) ∧
    (∀ i ∈ S, ∀ j ∈ S, ∀ f, Map_d(R,i,j,f) → Map_d(D,i,j,f)) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ f g h, Map_d(R,i,j,f) →
      Map_d(R,j,k,g) → Map_d(R,i,k,h) → Product_d(f,g,h)⟫

structure Transport (Z : M.Models ZF) (D θ S R : M.Domain) : Prop extends Limit Z D θ where
  sub : M.MemberSubset S θ
  cofinal : ∀ l, M.mem l θ → ∃ i, M.mem i S ∧ M.mem l i
  pick : ∀ {i j}, M.mem i S → M.mem j S → M.mem i j → ∃ f, Map_d R i j f
  leg : ∀ {i j f}, M.mem i S → M.mem j S → Map_d R i j f → Map_d D i j f
  comp : ∀ {i j k f g h}, M.mem i S → M.mem j S → M.mem k S →
    Map_d R i j f → Map_d R j k g → Map_d R i k h → Product_d f g h

theoremₛ transport_iff (Z : M.Models ZF) : Transport_d D θ S R ↔ Transport Z D θ S R := by
  constructor
  · rintro ⟨l,d,s,c,a,b,t⟩
    exact ⟨⟨⟨l.1,d⟩,l⟩,s,c,fun {_ _} x y => a _ x _ y,fun {_ _ _} x y => b _ x _ y _,
      fun {_ _ _ _ _ _} x y z => t _ x _ y _ z _ _ _⟩
  intro q
  exact ⟨q.lim,q.diag,q.sub,q.cofinal,fun _ x _ => q.pick x,fun _ x _ y _ => q.leg x y,
    fun _ x _ y _ z _ _ _ => q.comp x y z⟩

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ high (it : M.mem i θ) (jt : M.mem j θ) :
    ∃ k, M.mem k S ∧ M.mem i k ∧ M.mem j k := by
  obtain ⟨l,lt,il,jl⟩ := higher Z ctx.lim it jt
  obtain ⟨k,ks,lk⟩ := ctx.cofinal _ lt
  have tr := (ctx.ord.mem (ctx.sub _ ks)).transitive
  exact ⟨k,ks,tr _ lk _ il,tr _ lk _ jl⟩

theoremₛ unique (is' : M.mem i S) (js : M.mem j S) (f₀ : Map_d R i j f)
    (g₀ : Map_d R i j g) : f = g := by
  obtain ⟨k,ks,jk⟩ := ctx.cofinal _ (ctx.sub _ js)
  obtain ⟨_,p⟩ := ctx.pick js ks jk
  obtain ⟨_,t⟩ := ctx.pick is' ks ((ctx.ord.mem (ctx.sub _ ks)).transitive _ jk _ f₀.1)
  have jt := ctx.sub _ js
  have kt := ctx.sub _ ks
  obtain ⟨_,_,ci⟩ := ctx.cell (ctx.sub _ is')
  obtain ⟨_,_,cj⟩ := ctx.cell jt
  have mf := ctx.leg is' js f₀
  have mg := ctx.leg is' js g₀
  have mp := ctx.leg js ks p
  apply graph_eq Z (ctx.arrow jt ci cj mf).fn (ctx.arrow jt ci cj mg).fn
  intro x y z xy xz
  obtain ⟨_,e⟩ := ctx.get kt mp (ctx.bounds jt mf xy).2
  obtain ⟨_,d⟩ := ctx.get kt mp (ctx.bounds jt mg xz).2
  have eq := ctx.value kt (ctx.leg is' ks t) (ctx.comp is' js ks f₀ p t _ _ _ xy e)
    (ctx.comp is' js ks g₀ p t _ _ _ xz d)
  exact ctx.uniq kt ⟨_,mp,e⟩ ⟨_,mp,eq.symm ▸ d⟩

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo

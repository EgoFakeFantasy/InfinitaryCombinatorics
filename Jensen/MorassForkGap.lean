import MorassDivergence

/-! # A split leaves room for earlier maps

Distinct images of a single point straddle the old width. Below the
width one can finish a factorization with the identity, which bounds
the entire range and not only the chosen point.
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

namespace Stage
variable (ctx : Stage Z D h)
include ctx

theoremₛ straddle (jh : M.mem j h) (s : M.SuccessorOf j k) (c : Cell_d D k u B)
    (e : Edge_d D k a j y) (d : Edge_d D k a j z) (ne : y ≠ z) :
    (M.mem y u ∧ ¬ M.mem z u) ∨ (M.mem z u ∧ ¬ M.mem y u) := by
  have kj := s.predecessor_mem
  have kh := ctx.down jh kj
  obtain ⟨_,_,r⟩ := ctx.cell jh
  obtain ⟨f,g,mf,fix,mg,⟨b,bu,low,_,jump,out⟩,cases⟩ := (ctx.row jh r).fork s c
  have F := (ctx.row jh r).map kj c mf
  have G := (ctx.row jh r).map kj c mg
  have cross {x v} (ax : Rd_entry_d a x f) (av : Rd_entry_d a v g) (n : x ≠ v) :
      M.mem x u ∧ ¬ M.mem v u := by
    have au := (F.fn.bound_l ax).1
    have eq := F.eq (fix a au) ax
    subst x
    refine ⟨au,?_⟩
    intro vu
    exact n (G.eq (low a (G.below_cut Z (ctx.row kh c).1 bu jump out av vu)) av)
  obtain ⟨_,m,ay⟩ := e
  obtain ⟨_,n,az⟩ := d
  rcases cases _ (ctx.entry jh r m) with rfl|rfl <;>
    rcases cases _ (ctx.entry jh r n) with rfl|rfl
  · exact (ne (F.eq ay az)).elim
  · exact .inl (cross ay az ne)
  · exact .inr (cross az ay ne.symm)
  exact (ne (G.eq ay az)).elim

theoremₛ fit (jh : M.mem j h) (s : M.SuccessorOf j k)
    (c : Cell_d D k u B) (e : Edge_d D i x j y)
    (yu : M.mem y u) (pt : Pt_d D j z) (zu : ¬ M.mem z u) :
    ∃ f, Map_d D i j f ∧ Rd_entry_d x y f ∧
      ∀ t b, Rd_entry_d t b f → b = z ∨ M.mem b z := by
  have kj := s.predecessor_mem
  have kh := ctx.down jh kj
  obtain ⟨w,A,r⟩ := ctx.cell jh
  obtain ⟨f,_,mf,fix,_⟩ := (ctx.row jh r).fork s c
  have m : Map_d D k j f := ⟨kj,w,A,r,mf⟩
  have bound {t b} (tb : Rd_entry_d t b f) : b = z ∨ M.mem b z := by
    have tu := ctx.point kh c (ctx.bounds jh m tb).1
    obtain rfl := ctx.value jh m (fix t tu) tb
    rcases (ctx.row jh r).1.compare_eq_l Z.1 (ctx.point jh r (ctx.bounds jh m tb).2)
      (ctx.point jh r pt) with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    exact (zu ((ctx.row kh c).1.transitive _ tu _ gt)).elim
  have ky : Edge_d D k y j y := ⟨_,m,fix _ yu⟩
  rcases pred_cases Z s e.lt with rfl|ik
  · have eq := ctx.uniq jh e ky
    subst x
    exact ⟨f,m,fix _ yu,fun _ _ a => bound a⟩
  obtain ⟨a,⟨g,n,xa⟩,b⟩ := ctx.chain jh ik kj e
  have eq := ctx.uniq jh b ky
  subst a
  obtain ⟨t,l,p⟩ := ctx.compose jh n m
  refine ⟨t,l,p _ _ _ xa (fix _ yu),?_⟩
  intro _ _ q
  obtain ⟨_,_,v⟩ := ctx.mid jh n m l p q
  exact bound v

end Stage

end InfinitaryCombinatorics.Jensen.Morass

import MorassComparisonTable

/-! # From cofinal comparison nodes to paths

Cancellation gives the missing intermediate comparison. Read its
realization at the two old positions. The resulting prescription
determines a unique path on every row, including the inserted rows.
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

namespace Prepared_d
variable (prep : Prepared_d G D h S)
include prep

theoremₛ bounds (a : Visit_d G h S y k u) : M.mem k h ∧ Pt_d D k u := by
  obtain ⟨i,ih,x,_,c⟩ := a
  have b := prep.1.place ih c
  exact ⟨b.1,b.2.2⟩

theoremₛ later (c : CofinalNode_d G h y) (o : M.IsOrdinal h) (lh : M.mem l h) :
    ∃ k u, M.mem l k ∧ Visit_d G h S y k u := by
  obtain ⟨i,ih,li,x,e⟩ := c _ lh
  obtain ⟨k,u,a⟩ := prep.2.2.2 _ ih _ _ e
  have b := prep.1.place ih a
  have lk : M.mem l k := by
    rcases b.2.1 with rfl|ik
    · exact li
    exact (o.mem b.1).transitive _ ik _ li
  exact ⟨k,u,lk,i,ih,x,e,a⟩

theoremₛ rise (kl : M.mem k l) (a : Visit_d G h S y k u) (b : Visit_d G h S y l v) :
    Edge_d D k u l v := by
  obtain ⟨i,ih,x,⟨f,e,xy⟩,t⟩ := a
  obtain ⟨j,jh,z,⟨g,d,zy⟩,w⟩ := b
  have ij := (prep.1.rows ih jh t w).1.mpr kl
  obtain ⟨r,m,xz,_⟩ := prep.2.1 _ ih _ jh ij _ _ _ _ _ e d xy zy
  obtain ⟨s,n,uv,_⟩ := prep.2.2.1 _ ih _ jh ij _ _ _ _ _ _ _ m xz t w
  exact ⟨s,n,uv⟩

theoremₛ thread (ctx : Stage Z D h) (c : CofinalNode_d G h y) :
    ∃ p, Thread_d G D h S y p := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ U,add := ⟪h ∪ W⟫
  obtainₛ A,_rel,read := ⟪k, u ∈ U | Visit_d(G,h,S,y,k,u)⟫ using I
  have e k u : Rd_entry_d k u A ↔ Visit_d G h S y k u := by
    refine (read k u).trans ⟨fun r => r.2.2,fun v => ?_⟩
    obtain ⟨kh,a⟩ := prep.bounds v
    exact ⟨(add k).mpr (.inl kh),(add u).mpr (.inr (bound _ _ a)),v⟩
  have g : Guide Z D h A := by
    refine ⟨ctx,fun {_ _} m => prep.bounds ((e _ _).mp m),?_,?_⟩
    · intro l lh
      obtain ⟨k,u,lk,a⟩ := prep.later c ctx.ord lh
      exact ⟨k,lk,u,(e _ _).mpr a⟩
    intro k u l v kl a b
    exact prep.rise kl ((e _ _).mp a) ((e _ _).mp b)
  obtain ⟨p,hp,m⟩ := g.path
  exact ⟨p,hp,fun k u v => m k u ((e _ _).mpr v)⟩

theoremₛ unique (ctx : Stage Z D h) (c : CofinalNode_d G h y)
    (p₀ : Thread_d G D h S y p) (q₀ : Thread_d G D h S y q) : p = q := by
  apply p₀.1.final ctx q₀.1
  intro i ih
  obtain ⟨k,u,ik,a⟩ := prep.later c ctx.ord ih
  exact ⟨k,ik,u,p₀.2 _ _ a,q₀.2 _ _ a⟩

end Prepared_d

end InfinitaryCombinatorics.Jensen.Morass

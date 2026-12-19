import MorassVirtualLimit

/-! # Extending the marked chain by the projected endpoint

The old marks retain their recurrent witnesses. At the new last
mark, cofinal projections supply the required witnesses.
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

theoremₛ Recurrent_d.mono (r : Recurrent_d D h Q q i a)
    (sub : M.MemberSubset Q W) : Recurrent_d D h W q i a := by
  refine ⟨r.1,?_⟩
  intro l lh
  obtain ⟨j,jh,lj,b,f,jb,m,ab,e⟩ := r.2 _ lh
  refine ⟨j,jh,lj,b,f,jb,m,ab,?_⟩
  intro x xa z xz y yz
  rcases e _ xa _ xz _ yz with b|⟨t,mt,d⟩
  · exact .inl b
  exact .inr ⟨t,sub _ mt,d⟩

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ virtual_chain (lim : M.IsLimitOrdinal h)
    (vp : VirtualPath_d G D h S i k g x a p) (jump : RecurrentJumps_d D h Q) :
    ∃ W, Chain_d D h W ∧ OrderedMarks_d D W ∧ M.MemberSubset Q W ∧
      GreatestMark_d D W p ∧ RecurrentMarks_d D h W := by
  obtainₛ W,read := ⟪Q ∪ {p}⟫
  have sub : M.MemberSubset Q W := fun _ m => (read _).mpr (.inl m)
  have mp := (read p).mpr (.inr rfl)
  have last (q) (m : M.mem q W) : UnderPath_d D q p := by
    rcases (read q).mp m with mq|e
    · exact .inr (fan.virtual_above vp lim mq)
    exact .inl e
  have chain : Chain_d D h W := by
    refine ⟨⟨p,mp⟩,?_,?_⟩
    · intro q m
      rcases (read q).mp m with mq|rfl
      · exact fan.path mq
      exact vp.1
    intro q m r n
    rcases (read q).mp m with mq|rfl
    · rcases (read r).mp n with mr|rfl
      · exact fan.chain.2.2 _ mq _ mr
      exact .inr (.inl (fan.virtual_above vp lim mq))
    rcases last r n with e|l
    · exact .inl e.symm
    exact .inr (.inr l)
  have ord : OrderedMarks_d D W := by
    intro A aw ne
    obtainₛ B,cut := ⟪q ∈ A | q ∈ Q⟫
    by_cases b : ∃ q, M.mem q B
    · obtain ⟨q,qb,e⟩ := fan.ordered B (fun _ m => ((cut _).mp m).2) b
      obtain ⟨qa,mq⟩ := (cut _).mp qb
      refine ⟨q,qa,?_⟩
      intro t ta
      rcases (read t).mp (aw _ ta) with mt|rfl
      · exact e _ ((cut _).mpr ⟨ta,mt⟩)
      exact .inr (fan.virtual_above vp lim mq)
    have eq (q) (qa : M.mem q A) : q = p := by
      rcases (read q).mp (aw _ qa) with mq|e
      · exact (b ⟨q,(cut q).mpr ⟨qa,mq⟩⟩).elim
      exact e
    obtain ⟨q,mq⟩ := ne
    exact ⟨q,mq,fun t mt => .inl ((eq _ mq).trans (eq _ mt).symm)⟩
  refine ⟨W,chain,ord,sub,⟨mp,last⟩,?_⟩
  intro q m l lh
  rcases (read q).mp m with mq|rfl
  · obtain ⟨j,jh,lj,b,r⟩ := jump.marks _ mq _ lh
    exact ⟨j,jh,lj,b,r.mono sub⟩
  obtain ⟨j,jh,lj,kj⟩ := higher Z lim lh fan.kh
  obtain ⟨b,jb⟩ := vp.1.get jh
  exact ⟨j,jh,lj,b,(fan.virtual_recurrent vp lim kj jb).mono sub⟩

end Fan

end InfinitaryCombinatorics.Jensen.Morass

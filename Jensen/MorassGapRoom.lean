import MorassGapOrder

/-! # Room at intermediate limits with no last mark

When a higher mark repeatedly lands at the previous width, every
strict predecessor that is already visible lands inside that width.
Finish the lower map with an inclusion at such a row.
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

set_predicate Jumps_d / jumpsAt_m (D h q) in M :=
  ⟪∀ i ∈ h, ∃ j ∈ h, i ∈ j ∧ ∃ k u B, Formula.satisfies_isSuccessor_iff(j,k) ∧
    Cell_d(D,k,u,B) ∧ rd_entry0_sat_l(j,u,q)⟫

set_predicate CofinalJumps_d / cofinalJumps_m (D h Q) in M :=
  ⟪∀ p ∈ Q, ∃ q ∈ Q, Below_d(D,p,q) ∧ Jumps_d(D,h,q)⟫

theoremₛ Closure_d.jump_room (c : Closure_d D h Q P) (ctx : Limit Z D h)
    (chain : Chain_d D h Q) (jumps : CofinalJumps_d D h Q) : Room_d D h P := by
  intro p mp i x ix
  obtain ⟨hp,r,mr,b⟩ := (c p).mp mp
  obtain ⟨q,mq,rq,jump⟩ := jumps r mr
  have hq := chain.2.1 _ mq
  have pq : Below_d D p q := by
    rcases b with eq|pr
    · exact eq.symm ▸ rq
    exact ctx.trans hp (chain.2.1 _ mr) hq pr rq
  obtain ⟨l,_,_,s⟩ := pq
  obtain ⟨m,mh,im,lm⟩ := ctx.above (hp.idx ix) (hp.idx s.1)
  obtain ⟨j,jh,mj,k,u,B,t,d,ju⟩ := jump _ mh
  obtain ⟨z,jz⟩ := hp.get jh
  have a := s.later ctx.toStage hp hq (ctx.earlier jh mj lm) jz ju
  obtain ⟨f,g,e,w⟩ := ctx.fit jh t d (hp.edge (ctx.earlier jh mj im) ix jz)
    a.lt (hq.point ju) (KP.mem_irrefl_d (ZF.modelsKP Z) _)
  exact ⟨j,jh,q,c.sub chain _ mq,u,z,f,ju,a.shadow,g,e,w⟩

end InfinitaryCombinatorics.Jensen.Morass

import MorassTwoLeftGraph

/-! # Left-branch realization and internal closure under composition -/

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


theoremₛ LeftGraph.fixed (r : LeftGraph D a b e m) : FixedBelow_d D a m :=
  ⟨fun _ l => (r.low _ l _).mpr rfl,fun _ l _ p => (r.point _ l _ p _).mpr rfl,
   fun _ l _ _ h => (r.image _ l _ _ h _).mpr rfl⟩

theoremₛ LeftGraph.embedding (r : LeftGraph D a b e m) (ctx : Stage Z D H)
    (bh : M.mem b H) (leg : Leg_d D a b e) : Embedding_d D a b m := by
  have ah := ctx.down bh leg.1
  have oa := ctx.ord.mem ah
  have ob := ctx.ord.mem bh
  have map : Map_d D a b e := leg
  obtain ⟨_,_,ca⟩ := ctx.cell ah
  obtain ⟨_,_,cb⟩ := ctx.cell bh
  have ar := ctx.arrow bh ca cb map
  refine ⟨⟨?_,?_,?_⟩,⟨(r.top b).mpr rfl,?_,?_,?_⟩,?_,?_⟩
  · intro i l
    rcases l with rfl|ia
    · exact ⟨b,.inl rfl,(r.top _).mpr rfl,fun _ h => (r.top _).mp h⟩
    exact ⟨i,.inr (ob.transitive _ leg.1 _ ia),r.fixed.1 _ ia,fun _ h => (r.low _ ia _).mp h⟩
  · intro i j x l ij lab
    rcases l with rfl|ia
    · obtain rfl := (r.top _).mp ij
      obtain ⟨y,xy⟩ := ctx.get bh map lab
      exact ⟨y,(ctx.bounds bh map xy).2,(r.last _ lab _).mpr xy,
        fun _ h => ctx.value bh map ((r.last _ lab _).mp h) xy⟩
    obtain rfl := (r.low _ ia _).mp ij
    exact ⟨x,lab,r.fixed.2.1 _ ia _ lab,fun _ h => (r.point _ ia _ lab _).mp h⟩
  · intro i j u v p l iu jv ip
    have ia := l.below oa ip.1
    obtain rfl := (r.low _ ia _).mp iu
    rcases l with rfl|ja
    · obtain rfl := (r.top _).mp jv
      obtain ⟨q,iq,h⟩ := ctx.compose bh ip map
      refine ⟨q,iq,(r.product _ _ ip _).mpr ⟨iq,h⟩,?_⟩
      intro t pt
      obtain ⟨it,g⟩ := (r.product _ _ ip _).mp pt
      obtain ⟨_,_,ci⟩ := ctx.cell (ctx.down ah ia)
      exact g.unique Z h (ctx.arrow ah ci ca ip) ar (ctx.arrow bh ci cb it) (ctx.arrow bh ci cb iq)
    obtain rfl := (r.low _ ja _).mp jv
    exact ⟨p,ip,r.fixed.2.2 _ ja _ _ ip,fun _ h => (r.image _ ja _ _ ip _).mp h⟩
  · intro i j u v ij l iu jv
    obtain rfl := (r.low _ (l.below oa ij) _).mp iu
    rcases l with rfl|ja
    · exact ((r.top _).mp jv).symm ▸ ob.transitive _ leg.1 _ ij
    exact ((r.low _ ja _).mp jv).symm ▸ ij
  · intro i x y u v l p q xy xu yv
    rcases l with rfl|ia
    · exact (ar.strict ((r.last _ p _).mp xu) ((r.last _ q _).mp yv)).mp xy
    exact ((r.point _ ia _ p _).mp xu).symm ▸ ((r.point _ ia _ q _).mp yv).symm ▸ xy
  · intro i j x y ia cr ij xy
    exact ((r.low _ ia _).mp ij).symm ▸ ((r.point _ ia _ cr.label _).mp xy).symm ▸ cr
  · intro i j k p q t u v w l ip jq kt h pu qv tw
    have ja := l.below oa jq.1
    obtain rfl := (r.image _ ja _ _ ip _).mp pu
    rcases l with rfl|ka
    · obtain ⟨jv,qe⟩ := (r.product _ _ jq _).mp qv
      obtain ⟨_,te⟩ := (r.product _ _ kt _).mp tw
      intro x y z xy yz
      obtain ⟨_,yd,dz⟩ := ctx.mid bh jq map jv qe yz
      exact te _ _ _ (h _ _ _ xy yd) dz
    exact ((r.image _ ka _ _ jq _).mp qv).symm ▸ ((r.image _ ka _ _ kt _).mp tw).symm ▸ h
  intro i j p x y q u v l ip xy pq xu yv
  obtain ⟨lx,ly⟩ := ctx.bounds (l.inside ctx.ord ah) (show Map_d D i j p from ip) xy
  obtain rfl := (r.point _ (l.below oa ip.1) _ lx _).mp xu
  rcases l with rfl|ja
  · exact ((r.product _ _ ip _).mp pq).2 _ _ _ xy ((r.last _ ly _).mp yv)
  exact ((r.image _ ja _ _ ip _).mp pq).symm ▸ ((r.point _ ja _ ly _).mp yv).symm ▸ xy

theoremₛ Space.left (bound : Space D H W K) (ctx : Stage Z D H) (bh : M.mem b H)
    (leg : Leg_d D a b e) :
    ∃ m, M.mem m K ∧ Embedding_d D a b m ∧ Left_d D a b e m := by
  obtain ⟨m,mk,r⟩ := bound.left_graph ctx bh leg
  exact ⟨m,mk,r.embedding ctx bh leg,leg,r.fixed,fun _ _ l p => (r.last _ l _).mpr p⟩

/-- All operations return representatives in one fixed set, including
products of embeddings with no prior size restriction on their codes. -/
set_predicate Operations_d / morassTwoOperations_m (D H K) in M :=
  ⟪(∀ a ∈ H, ∃ m ∈ K, Embedding_d(D,a,a,m) ∧ Unit_d(D,a,m)) ∧
    (∀ b ∈ H, ∀ a e, Leg_d(D,a,b,e) →
      ∃ m ∈ K, Embedding_d(D,a,b,m) ∧ Left_d(D,a,b,e,m)) ∧
    (∀ a ∈ H, ∀ b ∈ H, ∀ f, Embedding_d(D,a,b,f) →
      ∃ m ∈ K, Embedding_d(D,a,b,m) ∧ Equal_d(D,a,f,m)) ∧
    ∀ a ∈ H, ∀ c ∈ H, ∀ b f g, Embedding_d(D,a,b,f) → Embedding_d(D,b,c,g) →
      ∃ m ∈ K, Embedding_d(D,a,c,m) ∧ Vertical_d(D,a,f,g,m)⟫

set_predicate OperationsLaw_d / morassTwoOperationsLaw_m () in M :=
  ⟪∀ D H, Formula.satisfies_isOrdinal_iff(H) → Diagram_d(D,H) → ∃ K, Operations_d(D,H,K)⟫

def operations : Sentence := ⟨morassTwoOperationsLaw_m,morassTwoOperationsLaw_m_freeClosed⟩

theoremₛ operations_models (Z : M.Models ZF) : M.SatisfiesSentence operations := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoOperationsLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D H o d
  obtain ⟨_,K,p⟩ := space Z D H
  have ctx : Stage Z D H := ⟨o,d⟩
  exact ⟨K,fun _ h => p.unit ctx h,fun _ h _ _ l => p.left ctx h l,
    fun _ h _ m _ r => p.normalize ctx h m r,
    fun _ h _ m _ _ _ r s => p.multiply ctx h m r s⟩

theoremₛ operations_derives : Derives ZF operations :=
  of_models .extensionality fun _ => operations_models

end InfinitaryCombinatorics.Jensen.MorassTwo

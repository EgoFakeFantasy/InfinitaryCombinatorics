import MorassTwoRankClub

/-! # Comparing individual path values on a club

Matching equal global predecessor ranks embeds the closed initial
segment of one row into the other. Its last value is bounded by the
other endpoint, strictly if the two global ranks are strictly ordered.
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

set_predicate MatchRank_d / morassTwoMatchRank_m (D T p F S q i x y) in M :=
  ⟪∃ α, RankPoint_d(D,T,p,i,x,α) ∧ RankPoint_d(F,S,q,i,y,α)⟫

theoremₛ RankPoint_d.injective (h : RankPoint_d D T p i x α)
    (k : RankPoint_d D T p i y α) (ctx : Numbered Z D θ P T w) : x = y := by
  obtain ⟨r,s,u⟩ := h
  obtain ⟨t,b,v⟩ := k
  obtain rfl := ctx.inj u v
  exact (ctx.path (ctx.member u)).eq s.entry b.entry

namespace RankComparison
variable (ctx : RankComparison Z ω θ D P T w p β F Q S v q γ)
include ctx

theoremₛ embed (h : TraceIn_d D T p i F S q i)
    (u : Rd_entry_d i a p) (v' : Rd_entry_d i b q)
    (sa : M.SuccessorOf c a) (sb : M.SuccessorOf d b) :
    ∃ f, Arrow_d c d f ∧ ∀ x y, Rd_entry_d x y f → MatchRank_d D T p F S q i x y := by
  let I := pairs Z
  have mp := ctx.src.member ctx.left
  have mq := ctx.dst.member ctx.right
  obtainₛ f, fn, read := ⟪x ∈ c ↦ y ∈ d | MatchRank_d(D,T,p,F,S,q,i,x,y)⟫ using I
  case total =>
    intro x xc
    obtain ⟨α,r⟩ := RankPoint_d.get ctx.src mp u ((Le_d.pred Z sa).mp xc)
    obtain ⟨y,t⟩ := h α ⟨x,r⟩
    exact ⟨y,α,r,t⟩
  case unique =>
    rintro x _ _ _ ⟨_,m,n⟩ ⟨_,r,t⟩
    obtain rfl := m.unique ctx.src mp r
    exact n.injective t ctx.dst
  case bound =>
    rintro _ _ _ ⟨_,_,t⟩
    exact (Le_d.pred Z sb).mpr (t.bound (ctx.dst.path mq) v')
  have both {x y} (r : Rd_entry_d x y f) := ((read _ _).mp r).2
  refine ⟨f,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,fun _ _ => both⟩
  intro x z y l r t
  obtain ⟨_,a₁,a₂⟩ := both r
  obtain ⟨_,b₁,b₂⟩ := both t
  exact (a₁.strict ctx.src mp b₁).trans (a₂.strict ctx.dst mq b₂).symm

theoremₛ point (h : TraceIn_d D T p i F S q i)
    (u : Rd_entry_d i a p) (v' : Rd_entry_d i b q) :
    Le_d a b ∧ (M.mem β γ → M.mem a b) := by
  have mp := ctx.src.member ctx.left
  have mq := ctx.dst.member ctx.right
  have hp := ctx.src.path mp
  have hq := ctx.dst.path mq
  obtain ⟨_,_,c,z⟩ := hp.point u
  obtain ⟨_,_,d,t⟩ := hq.point v'
  have oa := ((ctx.src.row (hp.idx u) c).1.mem z)
  have ob := ((ctx.dst.row (hq.idx v') d).1.mem t)
  obtain ⟨_,oc,sa⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain ⟨_,od,sb⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ob
  obtain ⟨f,g,m⟩ := ctx.embed h u v' sa sb
  obtain ⟨y,ay⟩ := g.get sa.predecessor_mem
  have l := not_below_source Z g oc od ay
  obtain ⟨α,r,s⟩ := m _ _ ay
  obtain rfl := r.unique ctx.src mp (RankPoint_d.last ctx.left u)
  refine ⟨l.trans (s.bound hq v') ob,?_⟩
  intro lt
  have yb := (s.strict ctx.dst mq (RankPoint_d.last ctx.right v')).mpr lt
  rcases l with rfl|l
  · exact yb
  exact ob.transitive _ yb _ l

theoremₛ values : ∃ C, Oc_club_d θ C ∧ ∀ i, M.mem i C → ∀ x y,
    Rd_entry_d i x p → Rd_entry_d i y q → Le_d x y ∧ (M.mem β γ → M.mem x y) := by
  obtain ⟨C,c,s⟩ := ctx.club
  exact ⟨C,c,fun i m _ _ => ctx.point (s i m)⟩

end RankComparison

end InfinitaryCombinatorics.Jensen.MorassTwo

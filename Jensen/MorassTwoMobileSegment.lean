import MorassTwoStableSegment

/-! # Least paths without a cofinality assumption

Take a nonempty set of transported paths. Either the portion below
a chosen member is represented at its starting row, or an omitted
member below it becomes fixed. In either case one marked row sees
a nonempty initial segment. Minimize the values at that row in ZF.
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

namespace Transport
variable (ctx : Transport Z D θ S R)
include ctx

theoremₛ segment (freeze : FrozenGaps_d S R)
    (all : ∀ p, M.mem p A → Carried_d D θ S R p) (ne : ∃ p, M.mem p A) :
    ∃ i p, M.mem p A ∧ Rider_d D θ S R i p ∧
      ∀ q, M.mem q A → Below_d D q p → Rider_d D θ S R i q := by
  obtain ⟨p,pa⟩ := ne
  obtain ⟨i,v⟩ := all _ pa
  by_cases bad : ∃ q, M.mem q A ∧ Below_d D q p ∧ ¬ Rider_d D θ S R i q
  · obtain ⟨q,qa,b,miss⟩ := bad
    obtain ⟨_,r⟩ := all _ qa
    obtain ⟨j,_,s,t⟩ := v.frozen ctx freeze r.1 b miss
    refine ⟨j,q,qa,s,?_⟩
    intro u ua uq
    obtain ⟨_,c⟩ := all _ ua
    exact s.captures ctx t c.1 uq
  exact ⟨i,p,pa,v,fun q qa b => Classical.byContradiction fun m => bad ⟨q,qa,b,m⟩⟩

theoremₛ minimum (freeze : FrozenGaps_d S R)
    (all : ∀ p, M.mem p A → Carried_d D θ S R p) (ne : ∃ p, M.mem p A) :
    ∃ p, M.mem p A ∧ ∀ q, M.mem q A → UnderPath_d D p q := by
  obtain ⟨i,p,pa,r,lower⟩ := ctx.segment freeze all ne
  have it := ctx.sub _ r.2.1
  obtain ⟨u,_,c⟩ := ctx.cell it
  obtainₛ X, read := ⟪x ∈ u | ∃ q ∈ A, Rider_d(D,θ,S,R,i,q) ∧ rd_entry0_sat_l(i,x,q)⟫
  obtain ⟨z,iz⟩ := r.1.get it
  have zx := (read z).mpr ⟨ctx.point it c (r.1.point iz),p,pa,r,iz⟩
  obtain ⟨x,xx,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨z,zx⟩
  obtain ⟨xu,t,ta,s,ix⟩ := (read x).mp xx
  have small {q} (qa : M.mem q A) (v : Rider_d D θ S R i q) : UnderPath_d D t q := by
    obtain ⟨y,iy⟩ := v.1.get it
    have yu := ctx.point it c (v.1.point iy)
    apply (s.up_to ctx v ix iy).mpr
    rcases (ctx.row it c).1.compare_eq_l Z.1 xu yu with e|e|e
    · exact .inl e
    · exact .inr e
    exact (min _ ((read _).mpr ⟨yu,q,qa,v,iy⟩) e).elim
  refine ⟨t,ta,?_⟩
  intro q qa
  rcases (all q qa).compare ctx (all p pa) with e|l|l
  · exact e.symm ▸ small pa r
  · exact small qa (lower q qa l)
  obtain ⟨_,v⟩ := all _ qa
  exact (small pa r).trans (.inr l) ctx.toLimit s.1 r.1 v.1

end Transport

end InfinitaryCombinatorics.Jensen.MorassTwo

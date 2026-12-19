import MorassSegmentCoverage
import MorassPairMaps

/-! # A single retained family

Select whole charts whose inputs all survived. A marked endpoint is
enough by downward closure. The original transition witnesses still
work, so the filtered family itself has all ordinal-family properties.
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

set_predicate Kept_d / keptCharts_m (D Q R) in M :=
  ⟪∀ i F, rd_entry0_sat_l(i,F,R) ↔ rd_entry0_sat_l(i,F,Q) ∧
      ∀ x t, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(i,x,D)⟫

theoremₛ keep_charts (Z : M.Models ZF) (D Q : M.Domain) : ∃ R, Kept_d D Q R := by
  obtainₛ R, cut := ⟪z ∈ Q | ∃ i F, kpair_sat_l(z,i,F) ∧
    ∀ x t, rd_entry0_sat_l(x,t,F) → rd_entry0_sat_l(i,x,D)⟫
  refine ⟨R,?_⟩
  intro i F
  constructor
  · rintro ⟨z,k,m⟩
    obtain ⟨n,_,_,q,e⟩ := (cut _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k q
    exact ⟨⟨z,k,n⟩,e⟩
  rintro ⟨⟨z,k,m⟩,h⟩
  exact ⟨z,k,(cut _).mpr ⟨m,i,F,k,h⟩⟩

namespace Marking
variable (ctx : Marking Z ω κ θ Q D) (keep : Kept_d D Q R)
include ctx keep

theoremₛ marked_chart (p : MarkedEnd_d Q D β i) :
    ∃ F, Rd_entry_d i F R ∧ EndsAt_d F β := by
  obtain ⟨F,x,n,t,e,m⟩ := p
  obtain ⟨_,_,_,_,uk,a,_⟩ := ctx.family.2.2 _ _ n
  refine ⟨F,(keep _ _).mpr ⟨n,?_⟩,t⟩
  intro y b d
  rcases t.2 _ _ d with eq|l
  · change b = β at eq
    subst b
    exact a.inj Z (ctx.base.ord.mem uk) e d ▸ m
  exact ctx.marks.downward ctx.base.ord ctx.family m ((a.strict d e).mpr l)

theoremₛ subfamily : OrdinalFamily_d κ θ R := by
  refine ⟨?_,?_,?_⟩
  · intro β bt
    obtain ⟨C,c,h⟩ := ctx.retain bt
    exact ⟨C,c,fun i m => ctx.marked_chart keep (h i m)⟩
  · intro β bt α ab
    obtain ⟨l,lk,h⟩ := ctx.family.2.1 _ bt _ ab
    exact ⟨l,lk,fun i F e m => h i F e ((keep i F).mp m).1⟩
  intro i F m
  obtain ⟨ik,β,bt,u,uk,a,t,fix,crit,h⟩ := ctx.family.2.2 _ _ ((keep _ _).mp m).1
  exact ⟨ik,β,bt,u,uk,a,t,fix,crit,fun j H y e n => h j H y e ((keep _ _).mp n).1⟩

theoremₛ keeps : Retains_d κ θ Q R := by
  intro β bt l lk
  obtain ⟨i,_,li,m⟩ := (ctx.retain bt).above lk
  obtain ⟨F,e,h⟩ := ctx.marked_chart keep m
  exact ⟨i,i,F,F,li,li,((keep _ _).mp e).1,h,e,fun _ _ n => ⟨_,n⟩⟩

/-- In the partial system, a single segment transports every point
of the source chart whenever the anchor reappears. -/
theoremₛ transports (m : Rd_entry_d i F R) (n : Rd_entry_d j H R) (ij : M.mem i j)
    (e : Rd_entry_d x t F) (d : Rd_entry_d y t H) :
    ∃ f, Segment_d (pairs Z) ω i x j y f ∧ Product_d f H F := by
  obtain ⟨_,_,_,_,uk,a,_⟩ := (ctx.subfamily keep).2.2 _ _ m
  obtain ⟨jk,_,_,_,vk,b,_⟩ := (ctx.subfamily keep).2.2 _ _ n
  have src := ctx.reads _ _ ((keep _ _).mp m).1
  have dst := ctx.reads _ _ ((keep _ _).mp n).1
  obtain ⟨s,so,sx⟩ := KP.ordinal_successor_l (ZF.modelsKP Z)
    ((ctx.base.ord.mem uk).mem (a.fn.bound_l e).1)
  have sub := (ctx.base.ord.mem jk).transitive _ ij
  obtain ⟨f,c,p,xy,h,_⟩ := src.cancel dst ctx.base.hw sub a b
    (ctx.base.ord.mem uk) (ctx.base.ord.mem vk) e d sx so
  obtain ⟨g,r,l⟩ := h.segment so (ctx.base.ord.mem vk) c xy
  exact ⟨g,r,fun z w t u => p _ _ _ (l z w u)⟩

end Marking

end InfinitaryCombinatorics.Jensen.Morass

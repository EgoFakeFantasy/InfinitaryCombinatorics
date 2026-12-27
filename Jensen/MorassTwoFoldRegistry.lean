import MorassTwoFoldFromGate
import MorassTwoTopPrefix
import MorassTwoPointAction

/-! # The actual first new row is the horizontal completion

Read the registry in the extended diagram itself. Neither the row
nor its incoming maps are replaced by isomorphic copies.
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

namespace IndexedFold
variable (ctx : IndexedFold Z D N U V H L θ p J S R Q E P B w A T)
include ctx

theoremₛ entries (bounds : RowBounds_d D S R) (a g : M.Domain) :
    Rd_entry_d a g A ↔ Gate_d D N P B w a g := by
  constructor
  · rintro ⟨t,h,m⟩
    have r := ctx.table.2 _ ctx.nt _ _ ctx.lastCell
    rcases r with ⟨o,_⟩|⟨_,_,read⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.old_bound o)).elim
    obtain ⟨_,_,q,v⟩ := (read t).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h q
    exact ctx.to_gate bounds ((ctx.leg_iff ctx.nt).mpr v)
  intro gate
  have leg := ctx.from_gate gate
  exact (ctx.register ctx.nt leg.1 ctx.lastCell).mpr ((ctx.leg_iff ctx.nt).mp leg)

theoremₛ append (copy : Copies_d θ E F) : Append_d D N F w A := by
  refine ⟨fun _ m _ _ => (copy _ (ctx.target.transitive _ ctx.nt _ m) _ _).trans
    (ctx.previous (ctx.earlier_level m)),?_⟩
  intro v C
  refine (copy _ ctx.nt _ _).trans ⟨fun h => ctx.table.1.eq ctx.nt h ctx.lastCell,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ctx.lastCell

theoremₛ registry (bounds : RowBounds_d D S R) (bn : M.SuccessorOf C N)
    (front : Stage Z F G) (tg : M.mem θ G) (copy : Copies_d θ E F)
    (width : NarrowLevels_d F G κ) :
    ∃ K, MarkedEnd_d κ D N S R C F K ∧ ReadsColumns_d p J K T := by
  have oc := KP.successor_isOrdinal (ZF.modelsKP Z) ctx.low.ord bn
  have cg := (Le_d.succ_le Z bn oc ctx.target ctx.nt).inside front.ord tg
  have top := proper_stage front cg
  have add := ctx.append copy
  have row : TransportRow Z D N S R P B F C w A :=
    ⟨ctx.chain.line,bounds,ctx.paths,ctx.num,top,bn.predecessor_mem,add,ctx.entries bounds⟩
  obtain ⟨K,reg⟩ := transport_registry Z D N S R B A
  have e : TransportEnd_d κ D N S R C F K :=
    ⟨⟨bn,top.diag,add.1,fun _ l => width _ (front.down cg l)⟩,
      row.arrows reg,P,B,w,A,ctx.paths,
      ⟨ctx.num.fn,fun _ m => ctx.num.preimage m,fun _ _ _ m n => ctx.num.inj m n,
        fun _ _ _ _ m n => ctx.num.order m n⟩,add,reg,ctx.entries bounds⟩
  exact ⟨K,e.marked ctx.chain.line,(ctx.chain.read e ctx.column_rank).2⟩

end IndexedFold

end InfinitaryCombinatorics.Jensen.MorassTwo

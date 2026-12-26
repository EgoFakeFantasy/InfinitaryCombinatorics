import MorassTwoFactorReset
import MorassTwoRepetition

/-! # Moving an entire projected map upward

At a reset the non-inclusion branch sends every source value
outside the old width. Switching to it moves every value of the
terminal map, using the same stage and the same tail.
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


namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ reset_shift (rh : M.mem r H) (stop : Reset_d V k r) :
    ∃ g, Map_d V k r g ∧ ∀ x y, Rd_entry_d x y g → M.mem x y := by
  obtain ⟨s,a,A,c,pause⟩ := stop
  have rt := ctx.top.down ctx.hl rh
  have kt := ctx.top.down rt s.predecessor_mem
  obtain ⟨_,_,b⟩ := ctx.top.cell rt
  obtain ⟨f,g,h,fixed,j,⟨d,da,_,z,dz,out⟩,_⟩ := (ctx.top.row rt b).fork s c
  have m : Map_d V k r g := ⟨s.predecessor_mem,_,_,b,j⟩
  have n : Map_d V k r f := ⟨s.predecessor_mem,_,_,b,h⟩
  have lo := (ctx.top.row kt c).1
  have hi := (ctx.top.row rt b).1
  refine ⟨g,m,?_⟩
  intro x y xy
  obtain ⟨xa,yb⟩ := (ctx.top.arrow rt c b m).fn.bound_l xy
  have ny : ¬ M.mem y a := by
    intro ya
    have eq := ctx.top.uniq rt ⟨_,m,xy⟩ ⟨_,n,fixed _ ya⟩
    exact out (ctx.top.value rt m (pause g _ m (eq ▸ xy) _ da) dz ▸ da)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) lo (hi.mem yb) with eq|lt|lt
  · exact eq ▸ xa
  · exact (hi.mem yb).transitive _ lt _ xa
  exact (ny lt).elim

theoremₛ raise_reset (m : Map_d V i H f) (s : ViaReset_d V H i f k r p q) :
    ∃ g, Map_d V i H g ∧ ∀ x y, Rd_entry_d x y f → ∃ z, Rd_entry_d x z g ∧ M.mem y z := by
  obtain ⟨z,ip,rq,t⟩ := s
  have rt := ctx.top.down ctx.hl rq.1
  obtain ⟨_,h,rise⟩ := ctx.reset_shift rq.1 z
  obtain ⟨_,u,l⟩ := ctx.top.compose rt ip h
  obtain ⟨g,v,e⟩ := ctx.top.compose ctx.hl u rq
  have ir := ctx.top.raise_map (Initial.inclusions ctx.top) rt z.1.predecessor_mem ip
  refine ⟨g,v,?_⟩
  intro x y xy
  obtain ⟨w,d,a₀⟩ := ctx.top.mid ctx.hl ir rq m t xy
  obtain ⟨_,b⟩ := ctx.top.get rt h (ctx.top.bounds (ctx.top.down rt h.1) ip d).2
  obtain ⟨_,c⟩ := ctx.top.get ctx.hl rq (ctx.top.bounds rt h b).2
  exact ⟨_,e _ _ _ (l _ _ _ d b) c,(ctx.top.strict ctx.hl rq a₀ c).mp (rise _ _ b)⟩

theoremₛ higher_map (resets : ResetsAt_d V H) (m : Map_d V i H f) :
    ∃ g, Map_d V i H g ∧ ∀ x y, Rd_entry_d x y f → ∃ z, Rd_entry_d x z g ∧ M.mem y z := by
  obtain ⟨_,_,_,_,s⟩ := ctx.factor_reset resets m
  exact ctx.raise_reset m s

theoremₛ target_limit (resets : ResetsAt_d V H) : M.IsLimitOrdinal θ := by
  obtain ⟨_,c⟩ := ctx.last
  refine ⟨ctx.target,(ctx.top.row ctx.hl c).2.1,?_⟩
  intro x xt
  obtain ⟨_,ih⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,_,m,t,_⟩ := ctx.see_pair xt xt ih
  obtain ⟨_,n,h⟩ := ctx.higher_map resets m
  obtain ⟨_,e,b⟩ := h _ _ t
  exact ⟨_,ctx.terminal ⟨_,n,e⟩,b⟩

end LimitProjection

theoremₛ PanelLimit.repeats (ctx : PanelLimit Z D N U V H L θ R E)
    (family : PanelPieces_d D U V H R E A) (resets : ResetsAt_d V H) (at' : M.mem a θ) :
    Repeated_d E U A H θ a := by
  refine ⟨at',?_⟩
  intro i _ x y p m _
  obtain ⟨_,v⟩ := ctx.read_piece family m
  obtain ⟨_,n,h⟩ := ctx.higher_map resets v.ordinary
  obtain ⟨_,e,b⟩ := h _ _ v.hit
  obtain ⟨_,q,_⟩ := ctx.present family n e
  exact ⟨_,_,b,q⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

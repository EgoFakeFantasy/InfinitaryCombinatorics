import MorassTwoColumnRank
import MorassTwoColumnDescent

/-! # The canonical maps into a vertical limit row

The value at a representative is its column rank. The comparison
test gives strictness, and the same ordinal value at two stages
is equivalent to identification at a common later stage.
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


set_predicate AtColumn_d / morassTwoAtColumn_m (T i u x) in M :=
  ⟪∃ r, rd_entry0_sat_l(i,u,r) ∧ rd_entry0_sat_l(r,x,T)⟫

namespace ColumnRank_d
variable (rank : ColumnRank_d D U p T w)
include rank

theoremₛ source (m : AtColumn_d T i u x) : FibrePoint_d D p i u := by
  obtain ⟨_,r,t⟩ := m
  exact (rank.col t).site r

theoremₛ target (m : AtColumn_d T i u x) : M.mem x w := by
  obtain ⟨_,_,t⟩ := m
  exact rank.mem t

theoremₛ covers (m : M.mem x w) : ∃ i u, AtColumn_d T i u x := by
  obtain ⟨_,e⟩ := rank.from_rank m
  obtain ⟨i,u,r⟩ := (rank.col e).2.1
  exact ⟨i,u,_,r,e⟩

theoremₛ carries (t : AtColumn_d T i u x) (e : Coalesces_d D U p i u j v) :
    AtColumn_d T j v x := by
  obtain ⟨r,a,b⟩ := t
  exact ⟨r,((rank.col b).read a).mpr e,b⟩

theoremₛ single (Z : M.Models ZF) (m : AtColumn_d T i u x) (n : AtColumn_d T i u y) :
    x = y := by
  obtain ⟨_,a,b⟩ := m
  obtain ⟨_,c,d⟩ := n
  obtain rfl := (rank.col b).ext Z (rank.col d) a c
  exact rank.same_rank Z rank b d

theoremₛ map (ctx : Along Z D N U V H p) (h : FibrePoint_d D p i u) :
    ∃ x, AtColumn_d T i u x := by
  obtain ⟨r,c,t⟩ := ctx.column h
  obtain ⟨x,s⟩ := rank.get c
  exact ⟨x,r,t,s⟩

theoremₛ strict (ctx : Along Z D N U V H p) (m : AtColumn_d T i u x)
    (n : AtColumn_d T i v y) : M.mem u v ↔ M.mem x y := by
  obtain ⟨_,a,b⟩ := m
  obtain ⟨_,c,d⟩ := n
  exact (ctx.test (rank.col b) (rank.col d) a c).symm.trans (rank.lt b d)

theoremₛ same_iff (ctx : Along Z D N U V H p) (m : AtColumn_d T i u x)
    (n : AtColumn_d T j v y) : x = y ↔ Coalesces_d D U p i u j v := by
  refine ⟨?_,fun l => rank.single Z (rank.carries m l) n⟩
  rintro rfl
  obtain ⟨_,a,b⟩ := m
  obtain ⟨_,c,d⟩ := n
  rcases ctx.column_cmp (rank.col b) (rank.col d) with rfl|l|l
  · exact ((rank.col b).read a).mp c
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((rank.lt b d).mp l)).elim
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ ((rank.lt d b).mp l)).elim

theoremₛ injective (ctx : Along Z D N U V H p) (m : AtColumn_d T i u x)
    (n : AtColumn_d T i v x) : u = v :=
  ctx.single ((rank.same_iff ctx m n).mp rfl)

theoremₛ move (ctx : Along Z D N U V H p) (m : AtColumn_d T i u x)
    (a₀ : Rise_d D U p i u j v) : AtColumn_d T j v x :=
  rank.carries m (ctx.after a₀)

theoremₛ later (ctx : Along Z D N U V H p) (m : AtColumn_d T i u x)
    (ij : M.mem i j) (jh : M.mem j H) :
    ∃ v, Rise_d D U p i u j v ∧ AtColumn_d T j v x := by
  obtain ⟨_,l⟩ := ctx.rise (rank.source m) ij jh
  exact ⟨_,l,rank.move ctx m l⟩

end ColumnRank_d

theoremₛ Along.collapse (ctx : Along Z D N U V H p) (choice : M.Models ZFC)
    (hw : M.IsOmega ω) (bound : BoundedOmega_d ω H) : ∃ T w, ColumnRank_d D U p T w :=
  ctx.enumerate (ctx.minimum choice hw bound)

theoremₛ Along.collapse_iff (ctx : Along Z D N U V H p) :
    (∃ T w, ColumnRank_d D U p T w) ↔ ColumnMin_d D U p :=
  ⟨fun ⟨_,_,r⟩ => r.min Z,ctx.enumerate⟩

end InfinitaryCombinatorics.Jensen.MorassTwo

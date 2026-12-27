import MorassTwoTrackBounds

/-! # Why the construction must stop before κ

The initial indices form j, and the remaining indices inject into
the narrow source row. The cardinal comparison is internal to M.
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

theoremₛ EntranceRun.impossible (ctx : EntranceRun Z κ D U j a i X s P κ)
    (base : Base Z ω κ) (jk : M.mem j κ) : False := by
  have at' := ctx.rule jk (ctx.start jk)
  obtain ⟨⟨_,cj⟩,_,lab,leg,_⟩ := at'.2.2.1 (.inl rfl)
  obtain ⟨_,_,src,_⟩ := at'.1.top cj
  have st := (src.upper base.ord).low
  have in' := st.down src.2.1.predecessor_mem leg.1
  obtain ⟨w,A,c⟩ := st.cell in'
  have wk := src.2.2.2.1 _ in' _ _ c
  have sub : M.MemberSubset X w := fun _ e => st.point in' c (lab _ e)
  obtainₛ K, read := ⟪k ∈ κ | Le_d(j,k)⟫
  have small := ((few_mem Z wk).sub sub).subsize (ctx.active_bound (st.row in' c).1 sub read)
  have both : M.IsUnionOfTwo κ j K := by
    intro k
    rw [read]
    constructor
    · intro kk
      rcases base.ord.compare_eq_l Z.1 kk jk with e|h|h
      · exact .inr ⟨kk,.inl e.symm⟩
      · exact .inl h
      exact .inr ⟨kk,.inr h⟩
    exact fun h => h.elim (base.ord.transitive _ jk _) And.left
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ ((base.union (few_mem Z jk) small both).below base.reg.isCardinal
    base.ord))

end InfinitaryCombinatorics.Jensen.MorassTwo

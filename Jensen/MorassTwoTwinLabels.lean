import MorassTwoTailJumps

/-! # Eliminating the first bad column with two sets of labels

The second set does not have to account for the first move. The
first bad column argument asks for labels only above N on that track.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ LimitProjection.twin_min (ctx : LimitProjection Z D N U V H L θ)
    (ln : M.IsLimitOrdinal N) (arrows : LimitArrows_d V H J R K)
    (end₀ : TwinEnd_d V H N P Q K θ ξ p q)
    (lp : ColumnLabels_d D U H p J δ G) (lq : ColumnLabels_d D U H q J γ F)
    (th : M.mem t H) (wn : M.mem w N)
    (p₀ : TailJumps_d D U V H p N J G t w) (q₀ : TailJumps_d D U V H q ξ J F t N) :
    AllMin_d D U V H θ := by
  obtain ⟨_,cov,two⟩ := ctx.twin_targets arrows end₀
  obtain ⟨_,nξ,_,ap,aq,_⟩ := end₀
  intro y yt r a
  obtainₛ X, read := ⟪z ∈ θ | BadColumn_d(D,U,V,H,z)⟫
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,m,low⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,r,a,fail⟩⟩
  obtain ⟨zt,s,c,bad⟩ := (read _).mp m
  have minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e :=
    fun e ez h => low e ((read _).mpr ⟨ctx.target.transitive _ zt _ ez,h⟩) ez
  rcases two _ ((ctx.exposed ln c bad minimal).approached cov zt) with h|h
  · subst z
    obtain rfl := c.eq ap ctx.top ctx.hl
    exact bad (ctx.high_min ln ap minimal lp th wn p₀)
  subst z
  obtain rfl := c.eq aq ctx.top ctx.hl
  exact bad (ctx.high_min ln aq minimal lq th nξ q₀)

end InfinitaryCombinatorics.Jensen.MorassTwo

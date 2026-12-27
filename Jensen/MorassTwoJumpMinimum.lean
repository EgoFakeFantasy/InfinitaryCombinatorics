import MorassTwoJumpTest

/-! # Well-order of the columns is detected by entrance jumps

Take the first bad point. On each tail, a minimal recorded floor
would have to be supported at the endpoint, since every lower support
is eventually surpassed after a drop. The same minimal floor would
exclude any later endpoint record past that drop. Applying the argument
to the shorter tail gives a contradiction.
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


theoremₛ FinalCut.after_drop (ctx : FinalCut Z D N U V H p B)
    (drop : Drops_d D U p B i u k) (kj : M.mem k j) (f : RowFloor_d B j v) :
    ∃ w, Rise_d D U p i u j w ∧ M.mem v w := by
  obtain ⟨a,b,h,r,ab⟩ := drop
  have jh := ctx.site_idx (ctx.site f.1)
  obtain ⟨_,sa⟩ := ctx.rise (ctx.site h.1) kj jh
  obtain ⟨w,sb⟩ := ctx.rise (ctx.dest r) kj jh
  obtain ⟨_,jx,_,_,cell,l⟩ := ctx.dest sb
  have ow := (ctx.low.row (ctx.inside jx) cell).1.mem l
  exact ⟨w,ctx.compose r sb,(ctx.le f ((ctx.moves sa).mp h.1)).inside ow (ctx.rise_lt sa sb ab)⟩

namespace EndpointCut
variable (ctx : EndpointCut Z D N U V H L z p B)
include ctx

theoremₛ last_record (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e)
    (wz : M.mem w z) (min : JumpMin_d D U V H p z) (th : M.mem t H) :
    ∃ i u k, M.mem t i ∧ RowFloor_d B i u ∧ GapRecord_d D U V H p z i z u ∧
      M.mem k H ∧ ∀ j v, M.mem k j → RowFloor_d B j v → ¬ GapRecord_d D U V H p z j z v := by
  obtain ⟨X,sel⟩ := ctx.selection t
  obtain ⟨a,c,d,ta,_,h,r⟩ := ctx.cofinal minimal th wz
  obtain ⟨i,e,u,⟨rec',m⟩,least⟩ := min X ⟨a,c,d,r,(sel _ _ _ r).mpr ⟨ta,h⟩⟩
  obtain ⟨ti,f⟩ := (sel _ _ _ rec').mp m
  obtain ⟨k,kh,drop⟩ := ctx.drop f.1
  have no {j b v} (kj : M.mem k j) (f' : RowFloor_d B j v)
      (r' : GapRecord_d D U V H p z j b v) (step : SupportStep_d e b z) : False := by
    obtain ⟨y,s,vy⟩ := ctx.after_drop drop kj f'
    have tj := (ctx.ord.mem (ctx.site_idx (ctx.site f'.1))).transitive _ s.lt _ ti
    exact least j b v ⟨r',(sel _ _ _ r').mpr ⟨tj,f'⟩⟩ s.lt step y s vy
  rcases rec'.support ctx.top ctx.hl with eq|ez
  · subst e
    exact ⟨i,u,k,ti,f,rec',kh,fun _ _ kj h' r' => no kj h' r' (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨_,_,_,kj,eb,f',r'⟩ := ctx.cofinal minimal kh ez
  exact (no kj f' r' (.inl eb)).elim

theoremₛ bad_test (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e)
    (wz : M.mem w z) : ¬ JumpMin_d D U V H p z := by
  intro min
  obtain ⟨_,th⟩ := ctx.lim.2.1
  obtain ⟨_,_,_,_,_,_,kh,last⟩ := ctx.last_record minimal wz min th
  obtain ⟨_,_,_,kj,h,r,_⟩ := ctx.last_record minimal wz min kh
  exact last _ _ kj h r

end EndpointCut

namespace LimitProjection
variable (ctx : LimitProjection Z D N U V H L θ)
include ctx

theoremₛ jump_iff (ln : M.IsLimitOrdinal N)
    (ap : Ancestors_d V H z p) (minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e) :
    ColumnMin_d D U p ↔ JumpMin_d D U V H p z := by
  refine ⟨fun min => min.jumps (ctx.along ap),fun good => ?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,pos⟩ := ctx.bad_positive ap bad
  obtain ⟨B,cut⟩ := (ctx.along ap).final_cut bad
  have h : EndpointCut Z D N U V H L z p B := ⟨cut,ln,ctx.top,ctx.hl,ap⟩
  exact h.bad_test minimal pos good

theoremₛ jumps_iff (ln : M.IsLimitOrdinal N) :
    AllMin_d D U V H θ ↔ Jumps_d D U V H θ := by
  refine ⟨fun min => min.jumps ctx,?_⟩
  intro good y yt p ap
  obtainₛ X, read := ⟪z ∈ θ | BadColumn_d(D,U,V,H,z)⟫
  apply Classical.byContradiction
  intro fail
  obtain ⟨z,zx,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨y,(read _).mpr ⟨yt,p,ap,fail⟩⟩
  obtain ⟨zt,q,aq,bad⟩ := (read _).mp zx
  have minimal : ∀ e, M.mem e z → ¬ BadColumn_d D U V H e :=
    fun e ez h => min e ((read _).mpr ⟨ctx.target.transitive _ zt _ ez,h⟩) ez
  exact bad ((ctx.jump_iff ln aq minimal).mpr (good _ zt _ aq))

end LimitProjection

set_predicate JumpLaw_d / morassTwoJumpLaw_m () in M :=
  ⟪∀ D N U V H L θ, ProjectionAt_d(D,N,U,V,H,L,θ) →
    Formula.satisfies_isLimitOrdinal_iff(N) → (AllMin_d(D,U,V,H,θ) ↔ Jumps_d(D,U,V,H,θ))⟫

def jumpLaw : Sentence := ⟨morassTwoJumpLaw_m,morassTwoJumpLaw_m_freeClosed⟩

theoremₛ jumpLaw_models (Z : M.Models ZF) : M.SatisfiesSentence jumpLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoJumpLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U V H L θ view
  exact ((projectionAt_iff Z).mp view).jumps_iff

theoremₛ jumpLaw_derives : Derives ZF jumpLaw :=
  of_models .extensionality fun _ => jumpLaw_models

theoremₛ jumpLaw_in_L_derives : Derives ZF (inL jumpLaw) :=
  in_L _ fun _ h => jumpLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo

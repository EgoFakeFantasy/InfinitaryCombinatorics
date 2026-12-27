import MorassTwoGapFactors

/-! # Horizontal gaps reflect on every interval of levels

Only the image interval needs to have no missing level. At a limit
we refine the skipped point and the original map simultaneously.
At a successor we use the adjacent pivot or an earlier factor. No
assumption on how the three actions were encoded is needed.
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


set_predicate ReflectGaps_d / morassTwoReflectGaps_m (D a m j) in M :=
  ⟪∀ i u v f g t, SquareLeg_d(D,a,m,i,j,u,v,f,g) → LevelInterval_d(m,i,j,u,v) →
    ArrowGap_d(g,t) → GapPreimage_d(D,m,i,f,t)⟫

namespace GapFrame
variable (ctx : GapFrame Z D N a b m)
include ctx

theoremₛ reflect_step (prior : ∀ k, M.mem k j → ReflectGaps_d D a m k) :
    ReflectGaps_d D a m j := by
  intro i u v f g t q iv gap
  have r := ctx.image q
  have vn := ctx.target q.1 q.2.2.2.1
  rcases limit_or_next Z (ctx.low.ord.mem vn) r.1 with lim|⟨w,s⟩
  · obtain ⟨w,uw,wv,h⟩ := gap.earlier ctx.low vn lim r
    obtain ⟨k,kj,ik,kw⟩ := iv _ wv uw
    obtain ⟨_,_,_,_,l,d,mul,comp⟩ := ctx.factors q ik kj kw
    exact ctx.reflect_first q l.2.1 d.2.1 mul
      (prior _ kj _ _ _ _ _ _ l (ctx.restrict_interval q iv kj kw)
        (h _ _ (ctx.image l) (ctx.image d) comp))
  rcases pred_cases Z s r.1 with rfl|uw
  · exact ctx.reflect_adjacent q s gap
  have wv := s.predecessor_mem
  obtain ⟨k,kj,ik,kw⟩ := iv _ wv uw
  obtain ⟨_,_,_,_,l,d,mul,comp⟩ := ctx.factors q ik kj kw
  have wn := ctx.low.down vn wv
  obtain ⟨_,_,cu⟩ := ctx.low.cell (ctx.low.down vn r.1)
  obtain ⟨_,_,cw⟩ := ctx.low.cell wn
  obtain ⟨_,_,cv⟩ := ctx.low.cell vn
  have p := ctx.low.arrow wn cu cw (ctx.image l)
  have z := ctx.low.arrow vn cw cv (ctx.image d)
  have o := ctx.low.arrow vn cu cv r
  obtain ⟨_,e,_⟩ := id gap
  obtain ⟨_,tz⟩ := p.get (o.fn.bound_l e).1
  rcases gap.factors Z p z o (ctx.low.row vn cv).1 comp tz with left|right
  · exact ctx.reflect_first q l.2.1 d.2.1 mul
      (prior _ kj _ _ _ _ _ _ l (ctx.restrict_interval q iv kj kw) left)
  exact ctx.reflect_last q l d.2.1 mul tz (ctx.reflect_adjacent d s right)

theoremₛ reflect (q : SquareLeg_d D a m i j u v f g) (iv : LevelInterval_d m i j u v)
    (gap : ArrowGap_d g t) : GapPreimage_d D m i f t := by
  obtainₛ W, read := ⟪k ∈ N | ¬ ReflectGaps_d(D,a,m,k)⟫
  apply Classical.byContradiction
  intro bad
  have mem := (read j).mpr ⟨ctx.source q.1,fun h => bad (h _ _ _ _ _ _ q iv gap)⟩
  obtain ⟨_,l,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨_,mem⟩
  obtain ⟨kn,h⟩ := (read _).mp l
  apply h
  apply ctx.reflect_step
  intro x xk
  exact Classical.byContradiction fun no => min _ ((read _).mpr ⟨ctx.low.down kn xk,no⟩) xk

theoremₛ reflect_tail (q : SquareLeg_d D a m i j u v f g) (tail : Tail_d c a b m)
    (ci : Le_d c i) (gap : ArrowGap_d g t) : GapPreimage_d D m i f t :=
  ctx.reflect q (ctx.tail_interval q tail ci) gap

end GapFrame

set_predicate GapReflectionLaw_d / morassTwoGapReflectionLaw_m () in M :=
  ⟪∀ D N a b m, Formula.satisfies_isLimitOrdinal_iff(N) →
    Diagram_d(D,N) → a ∈ N → b ∈ N → Embedding_d(D,a,b,m) →
    ∀ j, ReflectGaps_d(D,a,m,j)⟫

def gapReflectionLaw : Sentence :=
  ⟨morassTwoGapReflectionLaw_m,morassTwoGapReflectionLaw_m_freeClosed⟩

theoremₛ gapReflectionLaw_models (Z : M.Models ZF) : M.SatisfiesSentence gapReflectionLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoGapReflectionLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N a b m lim diag an' bn em j i u v e g t q iv gap
  have ctx : GapFrame Z D N a b m := ⟨⟨lim.1,diag⟩,lim,an',bn,em⟩
  exact ctx.reflect q iv gap

theoremₛ gapReflectionLaw_derives : Derives ZF gapReflectionLaw :=
  of_models .extensionality fun _ => gapReflectionLaw_models

theoremₛ gapReflectionLaw_in_L_derives : Derives ZF (inL gapReflectionLaw) :=
  in_L _ fun _ h => gapReflectionLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo

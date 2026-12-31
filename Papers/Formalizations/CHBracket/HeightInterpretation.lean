import Formalizations.CHBracket.HeightTable
import Formalizations.CHBracket.HeightBound

/-!
# Interpreting split certificates on a successor row

An internal induction compares the bounded table to the forcing
relation for height. The comparison holds for every raw row
representative of an ordinal condition.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

set_predicate Failure_d / heightFailure_m (B R X Y b h F H i n) in S :=
  ⟪∃ p ∈ B, cell_sat_l(H,i,n,p,p) ∧ ∃ u ∈ X, rd_entry0_sat_l(u,p,F) ∧
    ¬ Transition.heightRank_sat_l(i,Y,R,X,b,h,n,u)⟫

namespace Slice
variable (v₁ : Grading.Slice Δ i j)
include v₁

theorem rank_step (hw : S.IsOmega w) (hm : S.mem m w) (sc : S.SuccessorOf n m)
    (hp : S.mem p' v₁.X) (e : Entry_d S p' p F)
    (st : Step_d (S := S) π.B π.R M i u p)
    (prev : ∀ u', S.mem u' v₁.X → Entry_d S u' u F → v₁.tr.Rank m u') :
    v₁.tr.Rank n p' := by
  obtain ⟨q,_,r,_,d,t⟩ := st
  obtain ⟨u',q',r',a,b,c,f⟩ := v₁.split_out d
  have both := v₁.tr.rank_pair v₁.sacks hw hm sc f (prev _ f.1 a)
  rcases t with l|l
  · exact v₁.tr.rank_down v₁.sacks hp ((v₁.read_order hp f.2.1 e b).mp l) both.1
  exact v₁.tr.rank_down v₁.sacks hp ((v₁.read_order hp f.2.2.1 e c).mp l) both.2

theorem rank (hw : S.IsOmega w) (h : Rules_d (S := S) w π.B π.R E M H)
    (ei : S.mem i E) (hn : S.mem n w) (hp : S.mem p' v₁.X) (e : Entry_d S p' p F)
    (cert : Cell_d (S := S) H i n p p) : v₁.tr.Rank n p' := by
  have zf' := ZFC.models_zf_l π.z
  have ow := hw.isOrdinal (ZF.modelsKP zf')
  let B := π.B
  let X := v₁.X
  let Y := v₁.B
  let R := v₁.R
  let b := v₁.tr.b
  let t := v₁.tr.t
  obtainₛ W,d' := ⟪n ∈ w | heightFailure_sat_l(B,R,X,Y,b,t,F,H,i,n)⟫
  by_contra bad
  have m : S.mem n W := (d' _).mpr ⟨hn,p,(Δ.code.bounds e).2,cert,p',hp,e,bad⟩
  obtain ⟨l,lw,min⟩ := ow.wellOrder.least W (fun _ a => ((d' _).mp a).1) ⟨_,m⟩
  obtain ⟨hl,y,hy,c',q,hq,eq,bad'⟩ := (d' _).mp lw
  by_cases ne : ∃ r, S.mem r l
  · obtain ⟨r,hr,s⟩ := hw.exists_predecessor_of_mem_of_nonempty zf' hl ne
    obtain ⟨u,hu,cell,st⟩ := ((h i ei l hl y hy).2 r hr
      ((next_index π.z.1 (ow.mem hl)).mpr s)).mp c'
    apply bad' (rank_step v₁ hw hr s hq eq st ?_)
    intro u' hu' e'
    by_contra no
    have irr := KP.mem_irrefl_d (ZF.modelsKP zf') l
    rcases min _ ((d' _).mpr ⟨hr,u,hu,cell,u',hu',e',no⟩) with c|lr
    · exact KP.mem_irrefl_d (ZF.modelsKP zf') _ ((c _).mp s.predecessor_mem)
    exact irr ((ow.mem hl).transitive _ s.predecessor_mem _ lr)
  exact bad' (v₁.tr.rank_zero v₁.sacks (fun _ l' => ne ⟨_,l'⟩) hq)

end Slice

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

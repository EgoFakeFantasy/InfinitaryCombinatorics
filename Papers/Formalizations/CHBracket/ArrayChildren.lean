import Formalizations.CHBracket.ArrayForks
import Formalizations.CHBracket.FrontPrefixes
import Formalizations.CHBracket.ArraySchedule

/-!
# Splitting a whole synchronized level in one coordinate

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

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Child_d / arrayChild_m (k B R L M n i F x u) in S :=
  ⟪∃ y p q r, historyTrunc_sat_l(n,x,y) ∧ rd_entry0_sat_l(y,p,F) ∧
    bifurcateRows_sat_l(k,B,R,L,M,i,p,q,r) ∧ arraySelect_sat_l(n,x,q,r,u)⟫

abbrev Child (g₀ : Grades π w) (n i F x u) :=
  Child_d (S := S) π.k π.B π.R π.L g₀.M n i F x u

theorem child_unique (ei : g₀.Active i) (h : Sync τ X J F)
    (u₁ : Child g₀ n i F x u) (u₂ : Child g₀ n i F x v) : u = v := by
  obtain ⟨_,_,_,_,t,e,f,s⟩ := u₁
  obtain ⟨_,_,_,_,t',e',f',s'⟩ := u₂
  obtain rfl := prefix_unique π.z t t'
  obtain rfl := fixed π.z h.1 e e'
  obtain ⟨rfl,rfl⟩ := g₀.fork_unique ei f f'
  exact select_eq s s'

theorem child (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (pw : S.IsPowerSetOf X n) (h : Sync τ X J F) (x : S.Domain) :
    ∃ u, S.mem u τ.Q ∧ Child g₀ n i F x u := by
  obtain ⟨y,t⟩ := truncate π.z n x
  obtain ⟨p,e⟩ := below h ((pw _).mpr (trunc_sub t))
  obtain ⟨q,r,f⟩ := g₀.fork ei (has h e)
  have l := τ.fork_live ei (τ.above ei ia) f (live h e)
  by_cases b : S.mem n x
  · exact ⟨r,l.2,y,p,q,r,t,e,f,fun _ => rfl,fun c => (c b).elim⟩
  exact ⟨q,l.1,y,p,q,r,t,e,f,fun c => (b c).elim,fun _ => rfl⟩

theorem child_shared (s : Schedule τ g₀ n J) (h : Sync τ X J F)
    (e : Append_d (S := S) n i J K) (ei : g₀.Active i)
    (jk : S.mem j π.k) (v₁ : Child g₀ n i F x u) (v₂ : Child g₀ n i F y v)
    (l : Agree_d (S := S) K j x y) (ua : π.Cut j u a) : π.Cut j v a := by
  obtain ⟨_,_,_,_,t,m,f,r⟩ := v₁
  obtain ⟨_,_,_,_,t',m',f',r'⟩ := v₂
  obtain ⟨b,pb⟩ := π.cut (.inr jk) f.1
  exact select_shared ei jk (fun ij => bit_eq e ij l) f f' pb
    (shared h jk m m' (previous s e t t' l) pb) r r' ua

theorem children (s : Schedule τ g₀ n J) (pw : S.IsPowerSetOf X n) (h : Sync τ X J F)
    (e : Append_d (S := S) n i J K) (ei : g₀.Active i) (ia : ¬ S.mem i τ.α)
    (Y : S.Domain) :
    ∃ G, Sync τ Y K G ∧ ∀ x u, Rd_entry_d x u G → Child g₀ n i F x u := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let M := g₀.M
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp' Y τ.Q
  obtainₛ G,b := ⟪z ∈ T | ∃ x u, kpair0_sat_l(z,x,u) ∧
    arrayChild_sat_l(k,B,R,L,M,n,i,F,x,u)⟫
  have r : Table Y τ.Q G (Child g₀ n i F) := cut_table kp' t b
  have a : ∀ x u, Rd_entry_d x u G → Child g₀ n i F x u :=
    fun _ _ c => ((r.2 _ _).mp c).2.2
  exact ⟨G,⟨r.graph (fun x _ => child ei ia pw h x)
    (fun _ _ _ _ _ _ l u => child_unique ei h l u),
    fun _ jk _ _ _ _ l u b' _ c => child_shared s h e ei jk (a _ _ l) (a _ _ u) b' c⟩,a⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.ArrayReturns

/-!
# Reading finite layers with one common schedule

Truncating the graph of the infinite schedule gives the finite schedule
of the chosen row. A difference of two histories of length n has a
witness below n, so the same cells are decided in either representation.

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

theorem diff_pos (u : S.MemberSubset x n) (v : S.MemberSubset y n)
    (ne : ¬ (S.mem r x ↔ S.mem r y)) : S.mem r n := by
  by_cases b : S.mem r x
  · exact u _ b
  by_cases c : S.mem r y
  · exact v _ c
  exact (ne (iff_of_false b c)).elim

set_predicate LevelAt_d / arrayLevelAt_m (T n F) in S :=
  ⟪∃ J, arrayAt_sat_l(T,n,J,F)⟫

set_predicate Node_d / arrayNode_m (T n x p) in S :=
  ⟪∃ F, LevelAt_d(T,n,F) ∧ rd_entry0_sat_l(x,p,F)⟫

set_predicate Offspring_d / arrayOffspring_m (k B R L M n i F G) in S :=
  ⟪∀ x v, rd_entry0_sat_l(x,v,G) → arrayBeyond_sat_l(k,B,R,L,M,n,i,F,x,v)⟫

abbrev Offspring (g₀ : Grades π w) (n i F G) :=
  Offspring_d (S := S) π.k π.B π.R π.L g₀.M n i F G

namespace Series
variable (v₀ : Series τ g₀ H p U D w T)
include v₀

theorem sync (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (a : At_d (S := S) T n J F) : ∃ X, S.IsPowerSetOf X n ∧ Sync τ X K F := by
  obtain ⟨X,b,h⟩ := (v₀.layer a).2.2
  refine ⟨X,b,h.1,?_⟩
  intro i ik x u y v e f l r ur
  exact shared h ik e f (fun _ m _ b => l _ m _ ((table _ _).mpr ⟨_,_,_,a,b⟩)) ur

theorem ready (ow : S.IsOrdinal w) (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (a : At_d (S := S) T n J F) : Ready_d (S := S) τ.α H K F := by
  have l := v₀.layer a
  obtain ⟨X,b,h⟩ := l.2.2
  rintro x u y v e f ⟨r,t,z⟩
  have rn := diff_pos ((b _).mp (site h e)) ((b _).mp (site h f)) z
  exact l.2.1 _ _ _ _ e f ⟨r,v₀.earlier ow a ((table _ _).mp t) rn,z⟩

theorem offspring (ow : S.IsOrdinal w) (table : ∀ r i, Rd_entry_d r i K ↔ Occurs_d (S := S) T r i)
    (a : At_d (S := S) T n J F) (b : At_d (S := S) T m O G)
    (nm : S.mem n m) (e : Rd_entry_d n i K) : Offspring g₀ n i F G := by
  obtain ⟨j,c,u⟩ := (v₀.between a b nm).1.2
  obtain rfl := fixed π.z (v₀.layer b).1.1 c (v₀.earlier ow b ((table _ _).mp e) nm)
  exact u

end Series
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

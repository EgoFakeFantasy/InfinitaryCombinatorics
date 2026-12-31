import Formalizations.CHBracket.QuotientSquare
import Formalizations.CHBracket.TailOrder

/-!
# Canonical children commute with synchronized projections

A projection up to the splitting coordinate cannot see the bit.
A later projection sees exactly the same ordered split whenever
the projected parents agree.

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

theorem low_cut (ei : g₀.Active i) (ji : j = i ∨ S.mem j i)
    (f : g₀.Fork i p q r) (pa : π.Cut j p a) : π.Cut j q a ∧ π.Cut j r a := by
  obtain ⟨hq,hr,_,b,pb,qb,rb⟩ := g₀.fork_spec ei f
  have ik := g₀.below ei
  have ba := π.past (.inr ik) ji f.1 pb pa
  exact ⟨π.compose (.inr ik) ji hq qb ba,π.compose (.inr ik) ji hr rb ba⟩

theorem same_split (ei : g₀.Active i) (jk : S.mem j π.k) (ij : S.mem i j)
    (f : g₀.Fork i p q r) (f' : g₀.Fork i p' q' r')
    (pa : π.Cut j p a) (pa' : π.Cut j p' a) :
    (∀ b, π.Cut j q b → π.Cut j q' b) ∧ (∀ c, π.Cut j r c → π.Cut j r' c) := by
  obtain ⟨l,lk,sc,h⟩ := g₀.next ei
  obtain ⟨x,y,z,px,qy,rz,v,m,n⟩ := g₀.read_fork f sc
  obtain ⟨x',y',z',px',qy',rz',v',m',n'⟩ := g₀.read_fork f' sc
  have lj := π.succ_le lk sc jk ij
  have ax := π.past (.inr jk) lj f.1 pa px
  obtain rfl := π.unique (π.compose (.inr jk) lj f'.1 pa' ax) px'
  obtain ⟨rfl,rfl⟩ := (h.1.2 _ px.1.1 _ qy.1.1 _ rz.1.1 v).2.2.2.2.2 _
    qy'.1.1 _ rz'.1.1 v'
  have ly := π.level_mono (.inr jk) lj qy.1
  have lz := π.level_mono (.inr jk) lj rz.1
  exact ⟨fun _ qb => π.restrict_meet (.inr jk) f'.1 ly m' pa'
    (π.cut_meet (.inr jk) f.1 ly m pa qb),
    fun _ rc => π.restrict_meet (.inr jk) f'.1 lz n' pa'
    (π.cut_meet (.inr jk) f.1 lz n pa rc)⟩

set_predicate Select_d / arraySelect_m (n x q r u) in S :=
  ⟪(n ∈ x → Formula.satisfies_extensionalEq_iff_eq(u,r)) ∧
    (¬ n ∈ x → Formula.satisfies_extensionalEq_iff_eq(u,q))⟫

theorem select_eq (s : Select_d (S := S) n x q r u) (t : Select_d (S := S) n x q r v) :
    u = v := by
  by_cases h : S.mem n x
  · exact (s.1 h).trans (t.1 h).symm
  exact (s.2 h).trans (t.2 h).symm

theorem select_le (ei : g₀.Active i) (f : g₀.Fork i p q r)
    (c : Select_d (S := S) n x q r u) : π.Le u p := by
  have l := (g₀.fork_spec ei f).2.2.1
  by_cases h : S.mem n x
  · rw [c.1 h]
    exact l.2.1
  rw [c.2 h]
  exact l.1

theorem select_low (ei : g₀.Active i) (ji : j = i ∨ S.mem j i)
    (f : g₀.Fork i p q r) (c : Select_d (S := S) n x q r u) (pa : π.Cut j p a) :
    π.Cut j u a := by
  have h := low_cut ei ji f pa
  by_cases e : S.mem n x
  · rw [c.1 e]
    exact h.2
  rw [c.2 e]
  exact h.1

theorem select_shared (ei : g₀.Active i) (jk : S.mem j π.k)
    (e : S.mem i j → (S.mem n x ↔ S.mem n y))
    (f : g₀.Fork i p q r) (f' : g₀.Fork i p' q' r')
    (pa : π.Cut j p a) (pa' : π.Cut j p' a)
    (c : Select_d (S := S) n x q r u) (d : Select_d (S := S) n y q' r' v)
    (ub : π.Cut j u b) : π.Cut j v b := by
  by_cases ij : S.mem i j
  · have t := same_split ei jk ij f f' pa pa'
    by_cases h : S.mem n x
    · rw [c.1 h] at ub
      rw [d.1 ((e ij).mp h)]
      exact t.2 _ ub
    rw [c.2 h] at ub
    rw [d.2 (fun m => h ((e ij).mpr m))]
    exact t.1 _ ub
  have ji : j = i ∨ S.mem j i := by
    rcases π.ord.compare_eq_l π.z.1 jk (g₀.below ei) with t|t|t
    · exact .inl t
    · exact .inr t
    exact (ij t).elim
  obtain rfl := π.unique (select_low ei ji f c pa) ub
  exact select_low ei ji f' d pa'

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.StageRoot

/-!
# The order modulo a root filter as a set-theoretic predicate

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

structure TailSystem (π : Filtration S) where
  α : S.Domain
  G : S.Domain
  Q : S.Domain
  cut : S.mem α π.k
  level : ∀ a, S.mem a G → π.Level α a
  up : ∀ a b, S.mem a G → π.Level α b → π.Le a b → S.mem b G
  pair : ∀ a b, S.mem a G → S.mem b G → ∃ c, S.mem c G ∧ π.Le c a ∧ π.Le c b
  live : ∀ p, S.mem p Q ↔ InTail π α (fun a => S.mem a G) p

set_predicate ModLe_d / tailLe_m (k B R L α G p q) in S :=
  ⟪∃ a ∈ G, ∃ r ∈ B, stageOver_sat_l(k,B,R,L,α,q,a,r) ∧ rd_entry0_sat_l(r,p,R)⟫

set_predicate ModKeep_d / tailKeep_m (k B R L N α G i m p q) in S :=
  ⟪∃ a ∈ G, ∃ r ∈ B, stageOver_sat_l(k,B,R,L,α,q,a,r) ∧ rd_entry0_sat_l(r,p,R) ∧
    keepsAt_sat_l(k,B,R,L,N,i,m,p,r)⟫

namespace TailSystem
variable (τ : TailSystem π)

abbrev Le (q p) := ModLe_d (S := S) π.k π.B π.R π.L τ.α τ.G p q
abbrev Keep (g₀ : Grades π w) (i m p q) :=
  ModKeep_d (S := S) π.k π.B π.R π.L g₀.N τ.α τ.G i m p q

theorem has (h : S.mem p τ.Q) : π.Has p := ((τ.live _).mp h).1

theorem root (h : S.mem p τ.Q) : ∃ a, S.mem a τ.G ∧ π.Cut τ.α p a := ((τ.live _).mp h).2

theorem at_root (h : S.mem p τ.Q) (c : π.Cut τ.α p a) : S.mem a τ.G := by
  obtain ⟨_,m,u⟩ := τ.root h
  exact π.unique u c ▸ m

theorem actual (h : S.mem q τ.Q) (v : π.Le q p) : τ.Le q p := by
  obtain ⟨a,m,u⟩ := τ.root h
  exact ⟨a,m,q,τ.has h,⟨π.rebase_refl (.inr τ.cut) (τ.has h),u⟩,v⟩

theorem refl (h : S.mem p τ.Q) : τ.Le p p := τ.actual h (π.refl (τ.has h))

theorem above (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) : τ.α = i ∨ S.mem τ.α i := by
  rcases π.ord.compare_eq_l π.z.1 τ.cut (g₀.below ei) with h|h|h
  · exact .inl h
  · exact .inr h
  exact (ia h).elim

theorem actual_keep (h : S.mem q τ.Q) (l : π.Le q p) (v : g₀.KeepsAt i m p q) :
    τ.Keep g₀ i m p q := by
  obtain ⟨a,t,u⟩ := τ.root h
  exact ⟨a,t,q,τ.has h,⟨π.rebase_refl (.inr τ.cut) (τ.has h),u⟩,l,v⟩

theorem keep_refl (ei : g₀.Active i) (hm : S.mem m w) (h : S.mem p τ.Q) :
    τ.Keep g₀ i m p p :=
  τ.actual_keep h (π.refl (τ.has h)) (g₀.keep_refl ei hm (τ.has h))

end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

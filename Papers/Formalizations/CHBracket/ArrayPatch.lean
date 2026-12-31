import Formalizations.CHBracket.ArrayLevels
import Formalizations.CHBracket.FrontPrefixes

/-!
# Propagating a refinement through an array

At a different history, only replace the prefix below the first
disagreeing coordinate. This is the greatest available refinement
with the prescribed prefix.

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

set_predicate Patch_d / arrayPatch_m (k B R L J F x u y v) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ Formula.satisfies_extensionalEq_iff_eq(u,v)) ∨
    ∃ i q a, arrayBoundary_sat_l(J,i,x,y) ∧ rd_entry0_sat_l(y,q,F) ∧
      restrict_sat_l(k,B,R,L,i,u,a) ∧ stageOver_sat_l(k,B,R,L,i,q,a,v)⟫

abbrev Patch (π : Filtration S) (J F x u y v) :=
  Patch_d (S := S) π.k π.B π.R π.L J F x u y v

theorem local_patch (d : Axes τ X J) (h : Sync τ X J F)
    (xp : Rd_entry_d x p F) (hu : S.mem u τ.Q) (l : π.Le u p)
    (my : S.mem y X) : ∃ v, S.mem v τ.Q ∧ Patch π J F x u y v := by
  by_cases eq : x = y
  · exact ⟨u,hu,.inl ⟨eq,rfl⟩⟩
  obtain ⟨i,b⟩ := first d (site h xp) my eq
  obtain ⟨ik,ai⟩ := axis d b.2
  obtain ⟨q,yq⟩ := below h my
  obtain ⟨a,pa⟩ := π.cut (.inr ik) (has h xp)
  obtain ⟨c,uc⟩ := π.cut (.inr ik) (τ.has hu)
  have qa := shared h ik xp yq b.1 pa
  have ca := π.mono (τ.has hu) (has h xp) l uc pa
  obtain ⟨v,t,vc⟩ := π.rebase_to (.inr ik) (has h yq) qa uc.1 ca
  exact ⟨v,τ.same_tail ik ai hu (π.rebase_le t).1 uc vc,.inr ⟨i,q,c,b,yq,uc,t,vc⟩⟩

theorem patch_self (r : Patch π J F x u x v) : u = v := by
  rcases r with c|⟨_,_,_,b,_⟩
  · exact c.2
  exact (different b.2 rfl).elim

theorem patch_other (d : Axes τ X J) (h : Sync τ X J F)
    (r : Patch π J F x u y v) (b : Boundary_d (S := S) J i x y)
    (yq : Rd_entry_d y q F) (ua : π.Cut i u a) : Over π i q a v := by
  rcases r with c|⟨_,_,_,e,t,z,m⟩
  · exact (different b.2 c.1).elim
  obtain rfl := unique d e b
  obtain rfl := fixed π.z h.1 t yq
  obtain rfl := π.unique z ua
  exact m

theorem patch_le (h : Sync τ X J F) (xp : Rd_entry_d x p F) (l : π.Le u p)
    (r : Patch π J F x u y v) (yq : Rd_entry_d y q F) : π.Le v q := by
  rcases r with ⟨rfl,rfl⟩|⟨_,_,_,_,t,_,m⟩
  · exact fixed π.z h.1 xp yq ▸ l
  obtain rfl := fixed π.z h.1 t yq
  exact (π.rebase_le m.1).2

theorem canonical (d : Axes τ X J) (h : Sync τ X J F)
    (r : Patch π J F x u y v) (s : Patch π J F x u y v') : v = v' := by
  rcases r with ⟨rfl,rfl⟩|⟨_,_,_,b,t,z,m⟩
  · exact patch_self s
  have c := patch_other d h s b t z
  exact π.rebase_equal m.1 c.1 m.2 c.2

theorem patch_table (τ : TailSystem π) (X J F x u : S.Domain) :
    ∃ G, Table X τ.Q G (Patch π J F x u) := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtain ⟨T,t⟩ := KP.kprod_exists_l kp' X τ.Q
  obtainₛ G,g := ⟪z ∈ T | ∃ y v, kpair0_sat_l(z,y,v) ∧ arrayPatch_sat_l(k,B,R,L,J,F,x,u,y,v)⟫
  exact ⟨G,cut_table kp' t g⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

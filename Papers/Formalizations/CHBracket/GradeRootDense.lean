import Formalizations.CHBracket.GradeRebase
import Formalizations.CHBracket.GradeMasks

/-!
# Density with respect to changes of the prefix only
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

set_predicate PrefixDense_d / prefixDenseRows_m (k B R L α D p) in S :=
  ⟪∀ q ∈ B, rebaseRows_sat_l(k,B,R,L,α,p,q) →
    ∃ r ∈ D, rebaseRows_sat_l(k,B,R,L,α,q,r)⟫

set_predicate RootChoice_d / rootChoiceRows_m (k w B R L E N α T D p) in S :=
  ⟪∀ q ∈ B, rebaseRows_sat_l(k,B,R,L,α,p,q) →
    ∃ r ∈ D, saveGrades_sat_l(k,w,B,R,L,E,N,T,q,r)⟫

set_predicate Patchable_d / patchableRows_m (k w B R L E N α T D A) in S :=
  ⟪∀ p ∈ B, RootChoice_d(k,w,B,R,L,E,N,α,T,D,p) →
    ∃ q ∈ B, saveGrades_sat_l(k,w,B,R,L,E,N,A,p,q) ∧ saveGrades_sat_l(k,w,B,R,L,E,N,T,p,q) ∧
      PrefixDense_d(k,B,R,L,α,D,q)⟫

namespace Filtration
variable (π : Filtration S)
abbrev PrefixDense (α D p) := PrefixDense_d (S := S) π.k π.B π.R π.L α D p
abbrev RootOpen (α D : S.Domain) :=
  ∀ p, S.mem p D → ∀ q, π.Rebase α p q → S.mem q D

theorem dense_rebase (h : π.PrefixDense α D p) (d : π.Rebase α p q) :
    π.PrefixDense α D q :=
  fun _ m e => h _ m (π.rebase_trans d e)

theorem rebase_further (v : π.Valid α) (ij : i = α ∨ S.mem i α) (d : π.Rebase i p q) :
    π.Rebase α p q := by
  obtain ⟨hp,_,_,u,h⟩ := d
  exact π.rebase_of_meet v hp (π.level_mono v ij u.1) h

theorem dense_join (ak : S.mem α π.k) (hp : π.Has p)
    (l : π.Rebase α p q) (h : π.Rebase α p r) (d : π.Divides q r p)
    (a : π.PrefixDense α D q) (b : π.PrefixDense α D r) :
    π.PrefixDense α D p := by
  intro u hu e
  obtain ⟨x,hx,xu,xq⟩ := d.2.2.2 _ hu (π.rebase_le e).2
  obtain ⟨z,xz⟩ := π.cut (.inr ak) hx
  obtain ⟨c,pc⟩ := π.cut (.inr ak) hp
  obtain ⟨v,g,vz⟩ := π.extend (.inr ak) hp pc xz.1
    (π.mono hx hp (π.trans hx hu hp xu (π.rebase_le e).2) xz pc)
  have link : ∀ j, π.Rebase α p j → π.Le x j → π.Rebase α j v := by
    intro j jj xj
    obtain ⟨s,js⟩ := π.cut (.inr ak) (π.rebase_le jj).1
    have vj := π.rebase_mono jj g.1 g.2.1 vz js (π.mono hx (π.rebase_le jj).1 xj xz js)
    exact ⟨(π.rebase_le jj).1,z,xz.1.1,vz,g.1,vj,vz.2.1,fun _ m k t =>
      g.2.2.2 _ m (π.trans m (π.rebase_le jj).1 hp k (π.rebase_le jj).2) t⟩
  have dense : π.PrefixDense α D v := xq.elim
    (fun w => π.dense_rebase a (link _ l w)) (fun w => π.dense_rebase b (link _ h w))
  obtain ⟨t,m,f⟩ := dense _ g.1 (π.rebase_refl (.inr ak) g.1)
  exact ⟨t,m,π.rebase_trans (link _ e xu) f⟩

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

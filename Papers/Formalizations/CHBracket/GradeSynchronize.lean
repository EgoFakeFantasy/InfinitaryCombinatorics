import Formalizations.CHBracket.GradePredense
import Formalizations.CHBracket.GradeAssemble

/-!
# Synchronizing two branches while retaining later requirements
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

set_predicate Earlier_d / earlierGrades_m (w E A T) in S :=
  ⟪∀ i ∈ E, ∀ m ∈ w, rd_entry0_sat_l(i,m,A) →
    ∀ j ∈ E, ∀ n ∈ w, rd_entry0_sat_l(j,n,T) → i ∈ j⟫

set_predicate Available_d / availableRows_m (k w B R L E N T D p) in S :=
  ⟪∀ q ∈ B, saveGrades_sat_l(k,w,B,R,L,E,N,T,p,q) →
    ∃ r ∈ D, saveGrades_sat_l(k,w,B,R,L,E,N,T,q,r)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Refinable_d / refinableRows_m (k w B R L E N T D A) in S using I :=
  ⟪∀ p ∈ B, Available_d(k,w,B,R,L,E,N,T,D,p) →
    ∃ q ∈ B, saveGrades_sat_l(k,w,B,R,L,E,N,A,p,q) ∧ saveGrades_sat_l(k,w,B,R,L,E,N,T,p,q) ∧
      finiteCoverRows_sat_l(w,B,R,D,q)⟫

namespace Grades
variable (g₀ : Grades π w)

abbrev Earlier (A T) := Earlier_d (S := S) w g₀.E A T
abbrev Available (T D p) := Available_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N T D p
abbrev Refinable (T D A) :=
  Refinable_d (pairing π.z) π.k w π.B π.R π.L g₀.E g₀.N T D A

theorem available_below (d : g₀.Available T D p) (s : g₀.Save T p q) :
    g₀.Available T D q :=
  fun _ h e => d _ h (g₀.save_trans s e)

theorem later_fork (ei : g₀.Active i)
    (after : ∀ k, g₀.Active k → ∀ l, S.mem l w → Rd_entry_d k l T → S.mem i k)
    (f₀ : g₀.Fork i p q r) : g₀.Save T p q ∧ g₀.Save T p r := by
  obtain ⟨hq,hr,d,_⟩ := g₀.fork_spec ei f₀
  have u : ∀ k, g₀.Active k → ∀ l, S.mem l w → Rd_entry_d k l T →
      g₀.KeepsAt k l p q ∧ g₀.KeepsAt k l p r := by
    intro k ek l hl e
    have ne : i ≠ k := by
      rintro rfl
      exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _ (after _ ek _ hl e)
    exact g₀.fork_away ei f₀ ek ne hl
  exact ⟨⟨f₀.1,hq,d.1,fun _ k _ l e => (u _ k _ l e).1⟩,
    f₀.1,hr,d.2.1,fun _ k _ l e => (u _ k _ l e).2⟩

theorem later_up (ei : g₀.Active i)
    (after : ∀ k, g₀.Active k → ∀ l, S.mem l w → Rd_entry_d k l T → S.mem i k)
    (f₀ : g₀.Fork i p q r) (f₁ : g₀.Fork i s t u) (sp : π.Le s p)
    (d : g₀.Save T q t) (v : g₀.Save T r u) : g₀.Save T p s := by
  refine ⟨f₀.1,f₁.1,sp,?_⟩
  intro k ek l hl e
  have ne : i ≠ k := by
    rintro rfl
    exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _ (after _ ek _ hl e)
  exact g₀.other_up ei ek ne hl f₀ f₁ sp (d.2.2.2 _ ek _ hl e) (v.2.2.2 _ ek _ hl e)

theorem sync (peel : g₀.Peel A C i m n)
    (after : ∀ k, g₀.Active k → ∀ l, S.mem l w → Rd_entry_d k l T → S.mem i k)
    (hp : π.Has p) (pa : π.Cut i p a) (lb : π.Level i b) (ba : π.Le b a) :
    ∃ q, π.Cut i q b ∧ g₀.Save C p q ∧ g₀.Save T p q ∧ π.Meet p b q := by
  obtain ⟨ei,_,_,_,del,early,_⟩ := peel
  have ik := g₀.below ei
  obtain ⟨q,u,v⟩ := π.extend (.inr ik) hp pa lb ba
  refine ⟨q,v,g₀.save_sub (g₀.save_prefix ik early hp lb u) del.sub,
    g₀.save_prefix ik ?_ hp lb u,u⟩
  intro k ek l hl e ki
  exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l π.z)) _
    ((π.ord.mem ik).transitive _ ki _ (after _ ek _ hl e))

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

import Formalizations.CHBracket.FanWide
import Formalizations.CHBracket.FanJobs

/-!
# Ground bounds on all the heights needed for splitting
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

variable {κ X Y A B R C Q : S.Domain}
open InfinitaryCombinatorics.CountableSupport.BinaryTree
namespace Fan
variable {w U T L E F G D H K I₀ p q r s t u v x y z n m l k i j a b : S.Domain}
local_alias "perf" => Perfect_d pairs w B T p
variable {c d h f g M N₀ V : S.Domain}

section
variable (I : kpair_convention_l.Interpretation S)

set_predicate Rise_d / rise_m (B T p h n m) in S using I :=
  ⟪n ⊆ m ∧ ∃ k A D, rd_entry0_sat_l(n,k,h) ∧ Layer_d(T,n,A) ∧
    Jobs_d(A,k,B,D) ∧ Full_d(p,n,m,D)⟫

set_predicate Code_d / code_m (p g c n i) in S using I :=
  ⟪∃ m E, rd_entry0_sat_l(n,m,g) ∧ Layer_d(p,m,E) ∧ rd_entry0_sat_l(E,i,c)⟫
end

include Z

theoremₛ jobs_unique (a : Jobs_d pairs A k B D) (b : Jobs_d pairs A k B E) : D = E := by
  obtain ⟨X,Y,x,y,d⟩ := a
  obtain ⟨U,V,u,v,e⟩ := b
  obtain rfl := Z.1.eq_of_same_members X U (fun t => (x t).trans (u t).symm)
  obtain rfl := Z.1.eq_of_same_members Y V (fun t => (y t).trans (v t).symm)
  exact Z.1.eq_of_same_members _ _ (fun t => (d t).trans (e t).symm)

theoremₛ heights (hw : S.IsOmega w) (v : perf) (r : S.IsSetFunctionFromTo pairs h w w) :
    ∃ f, S.IsSetFunctionFromTo pairs f w w ∧
      ∀ n m, Rd_entry_d n m f → Rise_d pairs B T p h n m := by
  let ρ := ((((Definable.nilEnv B).push B).push T).push p).push h
  let φ : BinarySchema 4 := { code := closedₛ rise_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n m : φ.denote ρ n m ↔ Rise_d pairs B T p h n m :=
    readₛ rise_sat_l pairs Z.1 ((ρ.push n).push m) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨f,t,u⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    obtain ⟨k,y,a⟩ := r.2.2 n hn
    obtain ⟨A,l⟩ := layer Z T n
    obtain ⟨D,d⟩ := jobs Z A k B
    have small := jobs_finite Z hw (finite_level Z hw v.2.1 v.1 hn (fun _ => (l _).mp)) y v.1 d
    obtain ⟨m,q,b,s⟩ := wide Z hw v hn small
    exact ⟨m,q,(read _ _).mpr ⟨b,k,A,D,a,l,d,s⟩⟩)
  exact ⟨f,t,fun n m k => (read n m).mp (u n m k)⟩

theoremₛ sufficient (hw : S.IsOmega w) (v : perf) (r : S.IsSetFunctionFromTo pairs h w w)
    (u : Rise_d pairs B T p h n l) (a : Rd_entry_d n k h)
    (b : Layer_d pairs T n A) (d : Jobs_d pairs A k B D)
    (lm : S.mem l m) (hm : S.mem m w) : S.mem n m ∧ Full_d pairs p n m D := by
  obtain ⟨o,j,A',E,i,b',d',z⟩ := u
  obtain rfl := r.1.2 _ _ _ a i
  obtain rfl := Z.1.eq_of_same_members A A' (fun _ => (b _).trans (b' _).symm)
  obtain rfl := jobs_unique Z d d'
  have om := (hw.isOrdinal kp).mem hm
  have ol := om.mem lm
  have on' := (hw.isOrdinal kp).mem (r.input_mem_of_pairMember a)
  have nm : S.mem n m := by
    rcases KP.ordinal_trichotomy_l kp on' ol with rfl|e|e
    · exact lm
    · exact om.transitive _ lm _ e
    exact (KP.mem_irrefl_d kp _ (o _ e)).elim
  exact ⟨nm,full_mono Z hw v hm (om.transitive.memberSubset lm)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h)) z⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

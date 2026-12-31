import Formalizations.CHBracket.FanCatalogue

/-!
# Choosing all ground tests at once from the localized levels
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

set_predicate Candidate_d / candidate_m (Y c t j E) in S :=
  ⟪E ⊆ Y ∧ ∃ i, rd_entry0_sat_l(E,i,c) ∧ rd_entry0_sat_l(j,i,t)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Common_d / common_m (Y K c r n A D C) in S using I :=
  ⟪C ⊆ Y ∧ ∀ E ∈ K, E ⊆ Y → ∀ i, rd_entry0_sat_l(E,i,c) → rd_entry0_sat_l(n,i,r) →
    ∀ s ∈ A, Heavy_d(E,s,D) → Both_d(E,s,C)⟫

variable (I : kpair_convention_l.Interpretation S) in
set_predicate Choice_d / choice_m (T B h g K c r n C) in S using I :=
  ⟪∃ m k A D Y, rd_entry0_sat_l(n,m,g) ∧ rd_entry0_sat_l(n,k,h) ∧ Layer_d(T,n,A) ∧
    Jobs_d(A,k,B,D) ∧ Layer_d(T,m,Y) ∧ Common_d(Y,K,c,r,n,A,D,C)⟫

include Z

theoremₛ common (hw : S.IsOmega w) (small : Finite_d pairs w D)
    (two : Two_d S B) (d : Jobs_d pairs A k B D) (y : S.Domain)
    (num : S.IsSetInjectionFromTo pairs c K w) (ls : Narrow.Lists_d pairs n r k m t) :
    ∃ C, Common_d pairs y K c r n A D C := by
  obtain ⟨P,hp⟩ := KP.kprod_exists_l kp k K
  obtainₛ R, law := ⟪x ∈ P | ∃ j E, kpair0_sat_l(x,j,E) ∧ candidate_sat_l(y,c,t,j,E)⟫
  have rel : Table k K R (Candidate_d (S := S) y c t) := cut_table kp hp law
  have listed : Listed k y R := by
    constructor
    · intro j E v
      obtain ⟨a,_,b,_⟩ := (rel.2 _ _).mp v
      exact ⟨a,b⟩
    intro j E U b v
    obtain ⟨_,_,_,i,u,g⟩ := (rel.2 _ _).mp b
    obtain ⟨_,_,_,i',q,l⟩ := (rel.2 _ _).mp v
    obtain rfl := ls.1.1.2 _ _ _ g l
    exact num.2 _ _ _ u q
  obtain ⟨C,m,f⟩ := split Z hw small two d listed
  refine ⟨C,m,fun E e a i b v => ?_⟩
  obtain ⟨j,l⟩ := ls.2 _ v
  exact f j E ((rel.2 _ _).mpr ⟨ls.1.input_mem_of_pairMember l,e,a,i,b,l⟩)

theoremₛ choices (hw : S.IsOmega w) (u : Catalogue pairs w B T K c L)
    (height : S.IsSetFunctionFromTo pairs g w w) (width : Narrow.Budget_d pairs w h)
    (pos : Narrow.Positive_d pairs w a) (tr : Narrow.Fits_d pairs w a h r) :
    ∃ F, S.IsSetFunctionFromTo pairs F w K ∧
      ∀ n C, Rd_entry_d n C F → Choice_d pairs T B h g K c r n C := by
  let ρ := (((((((Definable.nilEnv w).push T).push B).push h).push g).push K).push c).push r
  let φ : BinarySchema 7 := {
    code := closedₛ choice_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read n C : φ.denote ρ n C ↔ Choice_d pairs T B h g K c r n C :=
    readₛ choice_sat_l pairs Z.1 ((ρ.push n).push C) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨F,fn,l⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := K) (by
    intro n hn
    obtain ⟨m,hm,v⟩ := height.2.2 _ hn
    obtain ⟨k,hk,r'⟩ := width.1.1.2.2 _ hn
    obtain ⟨j,_,j'⟩ := pos.1.2.2 _ hn
    obtain ⟨t,ts⟩ := tr.2 _ _ _ r' j'
    obtain ⟨A,x⟩ := layer Z T n
    obtain ⟨D,d⟩ := jobs Z A k B
    obtain ⟨Y,y⟩ := layer Z T m
    have sm := ((u.codes _).mp (layer_finite Z hw u hn x)).2
    obtain ⟨C,g'⟩ := common Z hw (jobs_finite Z hw sm hk u.digits d) u.digits d Y u.number ts
    have ck := layer_finite Z hw u hm y
    obtain ⟨sub,i⟩ := (u.codes _).mp ck
    exact ⟨C,(u.codes _).mpr ⟨Miller.go g'.1 sub,ZF.finite_subset_l pairs zf i g'.1⟩,
      (read _ _).mpr ⟨m,k,A,D,Y,v,r',x,d,y,g'⟩⟩)
  exact ⟨F,fn,fun n C b => (read _ _).mp (l _ _ b)⟩

end Fan
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

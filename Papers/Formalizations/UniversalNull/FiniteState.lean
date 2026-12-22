import Formalizations.UniversalNull.PositiveLimit

/-! A strictly positive finitely additive probability on the given
algebra, with unit-interval values. One internal ultrafilter is used
for all elements of the algebra and all precisions simultaneously. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {o d e N O : M.Domain}
open CantorMass

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Probability_d / probability_m (w A R z f) in M using K₀ :=
  ⟪(∃ P, Formula.satisfies_isFunctionSpace_iff(P,w,w) ∧
      Formula.satisfies_isFunctionFromTo_iff(f,A,P)) ∧
    (∀ x r, entry_sat_l(x,r,f) → unitReal_sat_l(w,r) ∧
      (Formula.satisfies_extensionalEq_iff_eq(x,z) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_isEmpty_iff(k)) ∧
      ((∀ a ∈ A, entry_sat_l(a,x,R)) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧
      (¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ n k, entry_sat_l(n,k,r) ∧ ∃ i, i ∈ k)) ∧
    ∀ x y c r s t, entry_sat_l(x,r,f) → entry_sat_l(y,s,f) → entry_sat_l(c,t,f) →
      BooleanZF.meet_sat_d(A,R,x,y,z) → BooleanZF.join_sat_d(A,R,x,y,c) →
      realSum_sat_l(w,r,s,t)⟫

set_predicate Averaging_d / averaging_m () bound in M using K₀ :=
  ⟪∀ w A R z J I L F, Formula.satisfies_isOmega_iff(w) → algebra_sat_l(A,R,z) →
    panel_sat_l(A,R,z,J,F) → trials_sat_l(w,J,I,L) → Samples.positive_sat_l(w,A,z,L,F) →
    ∃ H f, FilterZF.maximal_sat_d(I,H) ∧ L ⊆ H ∧ Probability_d(w,A,R,z,f) ∧
      ∀ x r, entry_sat_l(x,r,f) → limit_sat_l(w,H,F,x,r)⟫
end

theoremₛ from_limits (hw : M.IsOmega w) (alg : Algebra_d pairs A R z)
    (panel : Panel_d pairs A R z J F) (trials : Trials_d pairs w J I L)
    (pos : Positive_d pairs w A z L F) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (sub : M.MemberSubset L H) (space : M.IsFunctionSpace pairs P w w)
    (fn : M.IsSetFunctionFromTo pairs f A P)
    (lim : ∀ x r, ent x r f → Limit_d pairs w H F x r) :
    Probability_d pairs w A R z f := by
  refine ⟨⟨P,space,fn⟩,?_,?_⟩
  · intro x r xr
    have hx := fn.input_mem_of_pairMember xr
    have v := lim x r xr
    refine ⟨real_limit Z hw trials ultra v,?_,?_,?_⟩
    · intro eq n k nk
      subst x
      exact null_limit Z trials panel ultra v nk
    · intro top n k nk
      exact full_limit Z hw trials panel ultra hx top v nk
    intro nz
    obtain_dep ⟨n,hn,fr⟩ := pos x hx nz
    exact positive_limit Z hw ultra sub v hn fr
  intro x y c r s t xr ys ct disj join
  exact sum_limit Z hw alg trials panel ultra (fn.input_mem_of_pairMember xr)
    (fn.input_mem_of_pairMember ys) disj join (lim x r xr) (lim y s ys) (lim c t ct)

theoremₛ averaging_in_model : Averaging_d pairs := by
  intro w A R z J I L F hw alg panel trials pos
  obtain_dep ⟨H,ultra,sub⟩ := FilterZF.uf_extend_l Z hw trials.2.1 trials.2.2
  obtain_dep ⟨P,f,space,fn,lim⟩ := limits_exist Z hw ultra A F
  exact ⟨H,f,ultra,sub,from_limits Z hw alg panel trials pos ultra sub space fn lim,lim⟩

def averaging : Sentence := ⟨averaging_m,averaging_m_freeClosed⟩

theoremₛ derives_averaging : Derives ZFC averaging := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (averaging_sat_l I₀ z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr (averaging_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

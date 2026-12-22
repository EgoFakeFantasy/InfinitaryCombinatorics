import Formalizations.UniversalNull.SampleTest

/-! The fixed graph and key precede the quantifier over all later light opens.
The positive condition depends on that open. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open RandomInput Guardrail.Prediction

variable (M : Structure.{u}) in
attribute [local simp] passes_m_freeClosed in
set_predicate ForcesTest_d / forcesTest_m (D V p g h l a b) in M
    using (5 : Nat), passes_m, passes_m_freeClosed :=
  ⟪force_at_anchor_sat_l(rowₛ[g,h,l,a,b],D,V,D,p,D)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate LaterTest_d / laterTest_m () bound in M using I₀ :=
  ⟪∀ w P D V f k, Formula.satisfies_isOmega_iff(w) → full_sat_l(w,P,D,V) →
    Formula.satisfies_isFunctionFromTo_iff(f,P,P) → RandomInput.uniform_sat_l(w,f) →
    separates_sat_l(w,f) → k ∈ w →
    ∃ g h l b, gname_sat_l(D,P,g) ∧ check_sat_l(P,w,h) ∧ check_sat_l(P,k,l) ∧ check_sat_l(P,f,b) ∧
      ∀ r ∈ w, (∃ j ∈ r, ∃ i ∈ j, i ∈ w) → ∀ O, CantorMass.open_sat_l(w,P,O) →
        CantorMass.light_sat_l(w,P,r,O) →
        ∃ A B n a, (∀ x, x ∈ A ↔ x ∈ P ∧ x ∉ O) ∧ CantorMass.closed_sat_l(w,P,A) ∧
          n ∈ w ∧ Formula.satisfies_isSuccessor_iff(n,k) ∧ slice_sat_l(w,P,n,k,A,B) ∧
          CantorMass.closed_sat_l(w,P,B) ∧ B ∈ D ∧ check_sat_l(P,A,a) ∧
          forcesTest_sat_l(D,V,B,g,h,l,a,b)⟫

theoremₛ laterTest_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    LaterTest_d pairs := by
  intro w P D V f k hw random ff uni sep hk
  have top := random.2.1.2.1
  have ord := random.2.2.1
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf top
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf top w
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf top k
  obtain_dep ⟨b,cb,nb,_⟩ := zf_check_l M zf top f
  refine ⟨g,h,l,b,ng,ch,cl,cb,?_⟩
  rintro r hr ⟨j,jr,i,ij,_⟩ O op lt
  obtain_dep ⟨A,B,n,diff,ca,hn,sn,sl,closed,hB⟩ :=
    test_condition Z hw random.2.1.1 random ij jr hr op lt hk
  obtain_dep ⟨a,ca',na,_⟩ := zf_check_l M zf top A
  refine ⟨A,B,n,a,diff,ca,hn,sn,sl,closed,hB,ca',?_⟩
  apply forces_countable_l ord zf enum onto passes_m passes_m_freeClosed _
    (Fin.cases ng.1 (Fin.cases nh (Fin.cases nl (Fin.cases na
      (Fin.cases nb (fun i => i.elim0)))))) hB (fun eq => KP.mem_irrefl_d kp D (eq ▸ hB))
  intro Ω gen gb ξ val
  have gt := gen.upward B P gb top (random.2.2.2.2 B hB)
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gt
  have gs := gname_value_l zf ord gen ng (val 0) e chk
  have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w h ch)
  have ek : ξ.bound 2 = e k := qval_unique_l (val 2) (chk k l cl)
  have ea : ξ.bound 3 = e A := qval_unique_l (val 3) (chk A a ca')
  have ef : ξ.bound 4 = e f := qval_unique_l (val 4) (chk f b cb)
  apply (passes_sat_l (pairing ez) ez.1 ξ).mpr
  change Passes_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3) (ξ.bound 4)
  rw [ew,ek,ea,ef]
  exact enter_test Z ez e inj all hw random ff uni sep hn sn sl gen gb gs

def laterTest : Sentence := ⟨laterTest_m,laterTest_m_freeClosed⟩

theoremₛ derives_laterTest : Derives ZFC laterTest := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (laterTest_sat_l (pairing z) z.1 η).mpr (laterTest_in_model z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

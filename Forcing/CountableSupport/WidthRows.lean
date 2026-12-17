import StemAgreement
import InternalTukey

/-! The finite coding argument for anti-localization. A slot of
width k selects at most k finite tuples. Give each tuple a different
coordinate, and copy just that digit into a common test function. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open Miller
variable {w h E L J H s i t f A y j X k : M.Domain}

def Codes (I : kpair_convention_l.Interpretation M) (w E : M.Domain) : Prop :=
  ∃ D, (∀ u, M.mem u D ↔ ∃ k, M.mem k w ∧ M.IsSetFunctionFromTo I u k w) ∧
    M.IsSetInjectionFromTo I E D w

theoremₛ codes (hw : M.IsOmega w) : ∃ E, Codes pairs w E := by
  have size : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨D,space,E,inj⟩ := ZF.fseq_countable_space_l pairs zf hw size
  exact ⟨E,D,space,inj⟩

/- At position t look for the code x assigned to t by the injection
L. A valid code specifies at most one value of the t-th digit. -/
variable (M : Structure.{u}) in
set_predicate Digit_d / digit_m (E L t a) in M :=
  ⟪∀ x u b, entry_sat_l(x,t,L) → entry_sat_l(u,x,E) → entry_sat_l(t,b,u) →
    Formula.satisfies_extensionalEq_iff_eq(b,a)⟫

theoremₛ test_digit (hw : M.IsOmega w) (code : Codes pairs w E)
    (assign : M.IsSetInjectionFromTo pairs L A k) (t : M.Domain) :
    ∃ a, M.mem a w ∧ Digit_d M E L t a := by
  obtain_dep ⟨D,space,coding⟩ := code
  by_cases seen : ∃ x u b, Entry_d M x t L ∧ Entry_d M u x E ∧ Entry_d M t b u
  · obtain_dep ⟨x,u,b,xt,ux,tb⟩ := seen
    obtain_dep ⟨_,_,fn⟩ := (space u).mp (coding.1.input_mem_of_pairMember ux)
    refine ⟨b,fn.output_mem_of_pairMember tb,?_⟩
    intro y v a yt vy ta
    have xy := assign.2 x y t xt yt
    subst y
    have uv := coding.2 u v x ux vy
    subst v
    exact fn.1.2 t a b ta tb
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  exact ⟨o,ho,fun x u b xt ux tb => (seen ⟨x,u,b,xt,ux,tb⟩).elim⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Test_d / test_m (w E h s i f) in M using I :=
  ⟪∀ k, entry_sat_l(i,k,h) → ∀ u, Formula.satisfies_isFunctionFromTo_iff(u,k,w) →
    ∀ x, entry_sat_l(u,x,E) → entry_sat_l(i,x,s) →
      ∃ t ∈ k, ∃ a, entry_sat_l(t,a,u) ∧ entry_sat_l(t,a,f)⟫

def Bounded (I : kpair_convention_l.Interpretation M) (w h s : M.Domain) : Prop :=
  ∀ i, M.mem i w → ∃ k, M.mem k w ∧ Entry_d M i k h ∧
    ∃ A, M.CardinalLessOrEqual I A k ∧ ∀ a, M.mem a w → Entry_d M i a s → M.mem a A

/-- One function agrees somewhere in k with every k-tuple whose
code is in the slot. This includes the case of an empty slot at k = 0. -/
theoremₛ test_row (hw : M.IsOmega w) (code : Codes pairs w E)
    (width : M.IsSetFunctionFromTo pairs h w w) (sl : Bounded pairs w h s)
    (hi : M.mem i w) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ Test_d pairs w E h s i f := by
  obtain_dep ⟨k,hk,ik,A,⟨L,assign⟩,bound⟩ := sl i hi
  let ρ := ((Definable.nilEnv w).push E).push L
  let φ : BinarySchema 2 := { code := closedₛ digit_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel t a : φ.denote ρ t a ↔ Digit_d M E L t a :=
    readₛ digit_sat_l M Z.1 ((ρ.push t).push a) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro t _
    obtain_dep ⟨a,ha,r⟩ := test_digit Z hw code assign t
    exact ⟨a,ha,(rel t a).mpr r⟩)
  obtain_dep ⟨_,_,coding⟩ := code
  refine ⟨f,fn,?_⟩
  intro l il u fu x ux ix
  have eq := width.1.2 i k l ik il
  subst l
  obtain_dep ⟨t,tk,xt⟩ := assign.1.2.2 x (bound x (coding.1.output_mem_of_pairMember ux) ix)
  obtain_dep ⟨b,tb⟩ := (fu.2.1 t).mp tk
  obtain_dep ⟨a,ta⟩ := (fn.2.1 t).mp ((hw.isOrdinal kp).transitive k hk t tk)
  exact ⟨t,tk,b,tb,((rel t a).mp (law t a ta) x u b xt ux tb).symm ▸ ta⟩

end WidthCoding

end InfinitaryCombinatorics.CountableSupport

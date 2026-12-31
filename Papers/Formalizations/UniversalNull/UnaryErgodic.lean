import Formalizations.UniversalNull.ThickKey
import Formalizations.UniversalNull.CylinderTransport
import CantorAlgebra

/-! Zero-one law for the full measurable algebra on one input.
The exceptional set may depend on the group element. This is the
single-label test for the spatial part of the sampler. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate InvariantInput_d / invariantInput_m (w P F A) in M using I₀ :=
  ⟪∀ f ∈ F, ∃ h W, unaryAction_sat_l(w,P,f,h) ∧ CantorMass.null_sat_l(w,P,W) ∧
    ∀ x ∈ A, x ∉ W → ∀ y, entry_sat_l(x,y,h) → y ∈ A⟫

set_predicate InputZeroOne_d / inputZeroOne_m () bound in M using I₀ :=
  ⟪∀ w P X F, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    Formula.satisfies_isCartesianProduct_iff(X,w,P) → family_sat_l(w,P,X,F) →
    ∀ A, CantorMass.meas_sat_l(w,P,A) → InvariantInput_d(w,P,F,A) →
      CantorMass.null_sat_l(w,P,A) ∨ CantorMass.almost_sat_l(w,P,P,A)⟫
end

variable (hw : M.IsOmega w) (py : pow P w) (space : prod X w P) (fam : Family_d pairs w P X F)
include hw py space fam

theoremₛ positive_overlap (ma : Meas_d pairs w P A) (pa : ¬ Null_d pairs w P A)
    (mb : Meas_d pairs w P B) (pb : ¬ Null_d pairs w P B) :
    ∃ f, M.mem f F ∧ ∀ h, UnaryAction_d pairs w P f h → ∀ W, Null_d pairs w P W →
      ∃ u, M.mem u A ∧ ¬ M.mem u W ∧ ∃ v, M.mem v B ∧ ent u v h := by
  obtain_dep ⟨r,hr,choose⟩ := common_tail Z hw py
  obtain_dep ⟨k,hk,i,hi,a,U,eu,left⟩ := thick_key Z hw py ma pa hr
  obtain_dep ⟨l,hl,j,hj,b,V,ev,right⟩ := thick_key Z hw py mb pb hr
  obtain_dep ⟨f,hf,send⟩ := carry_cylinder Z hw py space fam hk hl hi hj a b
  obtain_dep ⟨N,_,fp⟩ := (fam f).mp hf
  refine ⟨f,hf,?_⟩
  intro h act W nw
  obtain_dep ⟨D,nd,off⟩ := null_key Z hw py hk hi a nw
  obtain_dep ⟨t,ht,tu,tv,td⟩ := choose U V D eu ev nd
  obtain_dep ⟨x,hx,tx⟩ := attach Z hw py hi a t
  obtain_dep ⟨y,hy,ty⟩ := attach Z hw py hj b t
  obtain_dep ⟨u,hu,xu⟩ := unary_make Z hw py hk x
  obtain_dep ⟨v,hv,yv⟩ := unary_make Z hw py hl y
  exact ⟨u,left t ht tu x hx tx u hu xu,off t ht td x hx tx u hu xu,
    v,right t ht tv y hy ty v hv yv,send_code Z hw py fp act hu hv hk hl hx hy xu yv
      (send x y hx hy ⟨t,ht,tx,ty⟩)⟩

theoremₛ input_zero_one (meas : Meas_d pairs w P A) (fixed : InvariantInput_d pairs w P F A) :
    Null_d pairs w P A ∨ Almost_d pairs w P P A := by
  by_cases small : Null_d pairs w P A
  · exact .inl small
  right
  obtainₛ B,diff := ⟪x ∈ P | x ∉ A⟫
  have whole := meas_open Z hw py (open_of_clopen (CantorMass.full hw P))
  have comp := meas_diff Z hw py whole meas diff
  apply (almost_null Z (fun _ h => h) diff).mpr
  apply Classical.byContradiction
  intro pos
  obtain_dep ⟨f,hf,hit⟩ := positive_overlap Z hw py space fam meas small comp pos
  obtain_dep ⟨h,W,act,nw,keep⟩ := fixed f hf
  obtain_dep ⟨x,xa,xw,y,yb,xy⟩ := hit h act W nw
  exact ((diff y).mp yb).2 (keep x xa xw y xy)

def inputZeroOne : Sentence := ⟨inputZeroOne_m,inputZeroOne_m_freeClosed⟩

omit hw py space fam in
theoremₛ derives_inputZeroOne : Derives ZFC inputZeroOne := by
  apply Values.derive_on_countable_grounds
  intro N z _ _ η
  apply (inputZeroOne_sat_l (pairing z) z.1 η).mpr
  exact fun _ _ _ _ a b c d _ m fixed => input_zero_one z a b c d m fixed

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix

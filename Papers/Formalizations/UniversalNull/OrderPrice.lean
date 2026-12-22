import Formalizations.UniversalNull.ValuedPull

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion Samples

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate OrderPrice_d / orderPrice_m (w C S) in M using I₀ :=
  ⟪∃ A R z f, Forest.regular_sat_l(C,S,A,R,z) ∧ BooleanZF.cba_sat_l(A,R,z) ∧
    probability_sat_l(w,A,R,z,f)⟫

theoremₛ dense_isomorphism (oc : Cond_order_d M C S C) (od : Cond_order_d M D V D)
    (map : Dmap_d C S C D V D F) (ro : Regular_d M C S A R z)
    (reg : Regular_d M D V B T b) :
    ∃ h, M.IsSetBijectionFromTo pairs h B A ∧
      (∀ X Y U W, ent X U h → ent Y W h → (ent U W R ↔ ent X Y T)) ∧
      (∀ X U, ent X U h ↔ M.mem X B ∧ Rpull_d C C F X U) := by
  obtain_dep ⟨K,_,_,L,_,_,h,src,_,_,dst,_,_,bij,_,read⟩ :=
    Dmap_d.completion_l zf map oc od
  have ea := Z.1.eq_of_same_members K A fun x => (src _).trans (ro.1 _).symm
  have eb := Z.1.eq_of_same_members L B fun x => (dst _).trans (reg.1 _).symm
  subst K L
  refine ⟨h,bij,?_,read⟩
  intro X Y U W xu yw
  have hx := bij.1.1.input_mem_of_pairMember xu
  have hy := bij.1.1.input_mem_of_pairMember yw
  have hu := bij.1.1.output_mem_of_pairMember xu
  have hw := bij.1.1.output_mem_of_pairMember yw
  have sub := (((read X U).mp xu).2).order_l map od ((read Y W).mp yw).2
    ((reg.1 X).mp hx) ((reg.1 Y).mp hy)
  exact ((ro.2.2 U W).trans (and_iff_right hu |>.trans (and_iff_right hw))).trans
    (sub.trans ((reg.2.2 X Y).trans (and_iff_right hx |>.trans (and_iff_right hy))).symm)

theoremₛ price_by_dense (oc : Cond_order_d M C S C) (od : Cond_order_d M D V D)
    (map : Dmap_d C S C D V D F) :
    OrderPrice_d pairs w C S ↔ OrderPrice_d pairs w D V := by
  constructor
  · rintro ⟨A,R,z,f,ro,alg,pf⟩
    obtain_dep ⟨B,T,b,fam,empty,ord,big⟩ := ropen_completion_l zf od
    have reg : Regular_d M D V B T b := ⟨fam,empty,ord⟩
    obtain_dep ⟨h,iso,law,_⟩ := dense_isomorphism Z oc od map ro reg
    obtainₛ g,inv,rev := ⟪invₛ(h)⟫ via iso
    obtain_dep ⟨j,pj,_⟩ := carry_probability Z alg big inv (fun _ _ _ _ px qy =>
      (law _ _ _ _ ((rev _ _).mp px) ((rev _ _).mp qy)).symm) pf
    exact ⟨B,T,b,j,reg,big,pj⟩
  rintro ⟨B,T,b,f,reg,big,pf⟩
  obtain_dep ⟨A,R,z,fam,empty,ord,alg⟩ := ropen_completion_l zf oc
  have ro : Regular_d M C S A R z := ⟨fam,empty,ord⟩
  obtain_dep ⟨h,iso,law,_⟩ := dense_isomorphism Z oc od map ro reg
  obtain_dep ⟨j,pj,_⟩ := carry_probability Z big alg iso law pf
  exact ⟨A,R,z,j,ro,alg,pj⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

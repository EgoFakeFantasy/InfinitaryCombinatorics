import Formalizations.UniversalNull.PreparationInjection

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
variable {Ω : M.Domain → Prop}
variable (prep : Prepared pairs w a B R D S) (gen : Generic_d M B R B Ω)
local_alias "target" => extension_l M (ZFC.models_zf_l Z) B R B Ω
local_alias "loc" => extension_l M (ZFC.models_zf_l Z) e V e (fun p => M.mem p e ∧ Ω p)
variable (gb : Ω b) (ι : M.Domain → (target).Domain)
variable (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
variable (full : ∀ x y, (target).mem y (ι x) ↔ ∃ i, M.mem i x ∧ ι i = y)
variable (inj : Function.Injective ι)
local_alias "ez" => preserves_zfc_l prep.sys.order Z gen

include prep gen gb chk full inj in
theoremₛ cardinal_reflection (inf : M.IsInfiniteCardinal pairs w I) (small : card I a)
    (size : (target).CardinalLessOrEqual (pairing ez) (ι Y) (ι I)) : card Y I := by
  obtain_dep ⟨F,hf⟩ := size
  obtainₛ X,pr := ⟪Y × I⟫ using pairs
  have pr' : (target).IsCartesianProduct (pairing ez) (ι X) (ι Y) (ι I) :=
    image_product_l ι inj full pr
  have sub : (target).MemberSubset F (ι X) := by
    intro v hv
    obtain_dep ⟨y,i,vy⟩ := hf.1.1.1 v hv
    have yi : Entry_d (target) y i F := ⟨v,vy,hv⟩
    exact (pr' v).mpr ⟨y,hf.1.input_mem_of_pairMember yi,i,hf.1.output_mem_of_pairMember yi,vy⟩
  obtain_dep ⟨e,H,he,⟨p,hp,gp⟩,rows⟩ := injection_rows Z prep gen gb ι chk full inj small pr hf
  obtainₛ V,gr,rel := ⟪x,y ∈ e | entry_sat_l(x,y,R)⟫ using pairs
  obtain_dep ⟨g,j,m,checks,all,one,all',one',comm,T,_,ty⟩ :=
    subset_at_stage Z prep gen gb ι chk full sub he rel hp gp rows
  have ord := prep.sys.restricted_order Z he rel
  have z' := preserves_zfc_l ord Z g
  have ccc := prep.sys.restricted_ccc Z he rel (prep.ccc e he)
  refine ccc_cardinal_reflect_l ord Z g prep.omega ccc inf
    (show M.mem p e ∧ Ω p from ⟨hp,gp⟩) j one all checks ?_
  apply injection_down z' ez m one' all' (T := T)
  rw [comm,comm,ty]
  exact hf

include Z in
theoremₛ successor_of_reflection {N : Structure.{u}} (Z' : N.Models ZFC)
    (j : M.Domain → N.Domain) (one : Function.Injective j)
    (all : ∀ x y, N.mem y (j x) ↔ ∃ a, M.mem a x ∧ j a = y)
    (succ : M.IsCardinalSuccessor pairs Y I)
    (keep : N.CardinalLessOrEqual (pairing Z') (j Y) (j I) → card Y I) :
    N.IsCardinalSuccessor (pairing Z') (j Y) (j I) := by
  have bound v (hv : N.mem v (j Y)) : N.CardinalLessOrEqual (pairing Z') v (j I) := by
    obtain_dep ⟨x,hx,rfl⟩ := (all Y v).mp hv
    obtain_dep ⟨f,hf⟩ := ZF.cardinal_succ_bound_l pairs zf succ hx
    exact ⟨j f,image_injection_l j one all hf⟩
  have z' := ZFC.models_zf_l Z'
  have ord := image_ordinal_l j one all Z.1 (fun _ h => KP.mem_minimal_exists_d (ZF.modelsKP z') h) succ.1.1
  refine ⟨⟨ord,?_⟩,(image_member_l j one all).mpr succ.2.1,?_⟩
  · intro v hv eq
    obtain_dep ⟨f,hf⟩ := eq.symm z' (pairing Z')
    exact ZF.cardinal_not_le_member_l pairs zf succ.1 succ.2.1
      (keep (CantorMass.trans Z' ⟨f,hf.1⟩ (bound v hv)))
  intro v hv iv
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z') ord hv.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  exact (ZF.cardinal_not_le_member_l (pairing Z') z' hv iv (bound v gt)).elim

include prep gen gb chk full inj in
theoremₛ keep_three_successors (sa : M.IsCardinalSuccessor pairs a w)
    (sk : M.IsCardinalSuccessor pairs k a) (sc : M.IsCardinalSuccessor pairs c k)
    (cc : Ccc_d M pairs k B R B) :
    (target).IsCardinalSuccessor (pairing ez) (ι a) (ι w) ∧
    (target).IsCardinalSuccessor (pairing ez) (ι k) (ι a) ∧
    (target).IsCardinalSuccessor (pairing ez) (ι c) (ι k) := by
  have refl := CantorMass.refl Z
  have iw : M.IsInfiniteCardinal pairs w w :=
    ⟨ZF.omega_cardinal_l pairs zf prep.omega,refl w⟩
  have ik : M.IsInfiniteCardinal pairs w k :=
    ⟨sk.1,CantorMass.trans Z prep.inf.2 (inc Z (sk.1.1.transitive.memberSubset sk.2.1))⟩
  refine ⟨successor_of_reflection Z ez ι inj full sa
    (cardinal_reflection Z prep gen gb ι chk full inj iw prep.inf.2),
    successor_of_reflection Z ez ι inj full sk
      (cardinal_reflection Z prep gen gb ι chk full inj prep.inf (refl a)),
    successor_of_reflection Z ez ι inj full sc ?_⟩
  rintro ⟨f,hf⟩
  obtainₛ W,pr := ⟪k × k⟫ using pairs
  exact CantorMass.trans Z
    (ccc_injection_bound_l prep.sys.order Z gen cc gb (refl k) (refl k) pr ι inj full chk hf)
    (ZF.infinite_product_l pairs zf prep.omega ik (refl k) (refl k) pr)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

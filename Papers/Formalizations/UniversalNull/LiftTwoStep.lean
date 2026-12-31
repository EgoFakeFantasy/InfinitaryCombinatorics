import Formalizations.UniversalNull.LinkedSections
import Formalizations.UniversalNull.SectionHom

/-! Embed the entire checked two-step algebra in the recomputed two-step algebra. Reflection uses a larger-model generic through each old base condition. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (ck : Check_d M b w k) (bn : BookName_d M B R k t l)
    (ev : PoolEval_d M B b W r) (ng : Gname_d (M := M) B b G) (fu : fn U D Q)
    (codes : ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G r)
variable {P' A' T' t' W' C' S' D' V' k' z' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' z')
    (alg' : BooleanZF.Cba_d target D' V' z')
    (ck' : Check_d N₁ (ι b) (ι w) k')
    (varied : Varying_d N₁ (ι D) (ι U) (ι B) (ι R) k' t' (ι l) C' O')
    (ff : N₁.IsSetFunctionFromTo target h' (ι D) D')
    (map : ∀ a Y, Entry_d N₁ a Y h' ↔ N₁.mem a (ι D) ∧ EventClosure_d N₁ C' S' O' a Y)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "hitOld" => Prefix.InFiber M Z B R (fun p => Ξ (ι p))
local_alias "hitNew" => Prefix.InFiber N₁ Z' (ι B) (ι R) Ξ
variable (e : M.Domain → (Old).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Old).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → qv v (e a))
    (e' : N₁.Domain → (New).Domain) (ei' : Function.Injective e')
    (ef' : ∀ a y, (New).mem y (e' a) ↔ ∃ x, N₁.mem x a ∧ e' x = y)
    (ce' : ∀ a v, Check_d N₁ (ι b) a v → qv' v (e' a))
    (j : (Old).Domain → (New).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (New).mem y (j a) ↔ ∃ x, (Old).mem x a ∧ j x = y)
    (jv : ∀ s a, qv s a → qv' (ι s) (j a))
variable {P₀ A₀' T₀' L₀' E₀' Γ X₀' Y₀' H₀' K₀' z₀' g₀' : (Old).Domain}
    {P₁ A₁' T₁' X₁' Y₁' H₁' K₁' z₁' g₁' : (New).Domain}
    (va : qv A A₀') (vt : qv T T₀') (vp : qv t P₀)
    (va' : qv' A' A₁') (vt' : qv' T' T₁') (vp' : qv' t' P₁)
    (gb : Ξ (ι b)) (vl : qv l L₀') (vr : qv r E₀') (vg : qv G Γ)
variable (nr : Name_d M B r)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr gg in
theoremₛ all_links : LinkedSections Z Z' ι inj full ord gg D V z D' V' z' h' := by
  obtain_dep ⟨p,gp⟩ := (gs).inhabited
  have gb : Ξ (ι b) := (gs).upward _ _ gp step.base (top _ ((gs).proper _ gp).1)
  obtain_dep ⟨e,ce,ef,ee⟩ := check_map_l ord zf gs gb
  obtain_dep ⟨e',ce',ef',ei'⟩ := check_map_l ordN (ZFC.models_zf_l Z') gg gb
  obtain_dep ⟨j,ji,jf,jv⟩ := checked_extension Z Z' ι inj full ord gg
  obtain_dep ⟨A₀',va⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.1
  obtain_dep ⟨T₀',vt⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.1
  obtain_dep ⟨P₀,vp⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) names.2.2.1
  obtain_dep ⟨L₀',vl⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) bn.1
  obtain_dep ⟨E₀',vr⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) nr
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := R) (z := B) (U := fun p => Ξ (ι p)) ng.1
  obtain_dep ⟨A₁',va'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.1
  obtain_dep ⟨T₁',vt'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.2.1
  obtain_dep ⟨P₁,vp'⟩ := name_value_l (R := ι R) (z := ι B) (U := Ξ) names'.2.2.1
  exact link_sections Z hw py Z' ι inj full ord gg step big reg alg names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck' varied ff map e ee ef ce e' ei' ef' ce' j ji jf jv
    va vt vp va' vt' vp' gb vl vr vg

include Z Z' hw py inj full ord step big reg alg names ff onto in
theoremₛ lift_two_step_injective
    (linked : ∀ Ξ, ∀ gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ,
      LinkedSections Z Z' ι inj full ord gg D V z D' V' z' h')
    {x y v : N₁.Domain} (xv : Entry_d N₁ x v h') (yv : Entry_d N₁ y v h') : x = y := by
  obtain_dep ⟨X,hx,rfl⟩ := (full _ _).mp (ff.input_mem_of_pairMember xv)
  obtain_dep ⟨Y,hy,rfl⟩ := (full _ _).mp (ff.input_mem_of_pairMember yv)
  apply congrArg ι
  have le {X Y} (hx : M.mem X D) (hy : M.mem Y D)
      (xv : Entry_d N₁ (ι X) v h') (yv : Entry_d N₁ (ι Y) v h') : ent X Y V := by
    apply order_by_sections Z ord step big reg hw py names hx hy
    intro p hp _
    have ep := (im).mpr hp
    obtain_dep ⟨Ξ,g,gp⟩ := internal_generic_l ordN seq onto ep (proper Z' ep)
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,back⟩ := linked Ξ g
    exact ⟨_,old_generic Z Z' ι inj full g,gp,fun s => (back _ _ _ xv yv s).mp⟩
  exact alg.order.antisymm _ _ hx hy (le hx hy xv yv) (le hy hx yv xv)

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr onto in
theoremₛ lift_two_step :
    BooleanZF.Bh_d target (ι D) (ι V) (ι z) D' V' z' h' ∧
    (∀ x y v, Entry_d N₁ x v h' → Entry_d N₁ y v h' → x = y) := by
  have linked : ∀ Ξ, ∀ gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ,
      LinkedSections Z Z' ι inj full ord gg D V z D' V' z' h' :=
    fun Ξ gg => all_links Z hw py Z' ι inj full ord gg step big reg alg top names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck' varied ff map nr
  have hn := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  refine ⟨?_,fun _ _ _ =>
    lift_two_step_injective Z hw py Z' ι inj full ord step big reg alg names ff seq onto linked⟩
  apply hom_by_sections Z' ordN step' big' reg' alg' hn py' names' ff seq onto
    ((boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full alg))
  intro Ξ g
  obtain_dep ⟨e',K,H,a,F,J,ei,ef,ba,hf,hj,read,link,_⟩ := linked Ξ g
  exact ⟨preserves_zfc_l ordN Z' g,e',K,H,a,F,J,ei,ef,ba,hf,hj,read,link⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

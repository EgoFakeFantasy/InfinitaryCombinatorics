import Formalizations.UniversalNull.NamedMasks

/-! After changing the input, mask the substituted event. The conditional state at this event is read against the original mask, not against a transported mask. -/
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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R z) (masks : BooleanZF.Boolean_d pairs I J z)
    (qi : Inclusion_d pairs I J z A R z q) (ri : Inclusion_d pairs I J z B S z ρ)
    (input : ReopenedInput_d pairs w X Y z σ T D V b B S A R F q ρ g f u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {W' W'' : M.Domain}
variable {χ : M.Domain} (hom : BooleanZF.Bh_d pairs A R z A R z χ)
    (old : Charge_d pairs w X Y z σ) (fixed : ∀ x y, ent x y F → ent y y χ)
    (nt : NamedCharge_d M w D V b A R z t)
    (view : NamedCompositeView Z (D := D) (V := V) b u χ t)

section
variable (M : Structure.{u})
set_predicate CrossMaskLaw_d / crossMaskLaw_m (v H Γ W x d) bound in M :=
  ⟪∀ r s, entry_sat_l(x,r,H) → entry_sat_l(d,s,v) →
    ((∃ p ∈ Γ, p ∈ W) → valueEq_sat_l(r,s)) ∧ (¬ (∃ p ∈ Γ, p ∈ W) → ¬ nonzeroValue_sat_l(s))⟫
end

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate ChangedMasks_d / changedMasks_m (D V b A R q ρ χ u t) in M using I₀ :=
  ⟪∃ G, gname_sat_l(D,b,G) ∧
    ∀ x x' a y d W, entry_sat_l(x,x',χ) → entry_sat_l(a,y,q) → entry_sat_l(a,W,ρ) →
      BooleanZF.meet_sat_d(A,R,x',y,d) →
      ∃ i j k, check_sat_l(b,W,i) ∧ check_sat_l(b,x,j) ∧ check_sat_l(b,d,k) ∧
        force_all_anchor_sat_l[⟨crossMaskLaw_m,crossMaskLaw_m_freeClosed⟩] (rowₛ[u,t,G,i,j,k],D,V,D)⟫

include Z od hb top reg alg src masks qi ri input onto hw hom nt view in
theoremₛ changed_masks : ChangedMasks_d pairs D V b A R q ρ χ u t := by
  obtain_dep ⟨G,ng⟩ := gname_exists_l zf hb
  refine ⟨G,ng,?_⟩
  intro x x' a y d W xx' ay aw m
  obtain_dep ⟨i,ci,ni,_⟩ := zf_check_l M zf hb W
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb d
  refine ⟨i,j,k,ci,cj,ck,?_⟩
  let ξ : Env M 6 := ⟨Surface.sp_cons u (Surface.sp_cons t (Surface.sp_cons G (Surface.sp_cons i (Surface.sp_cons j (Surface.sp_cons k (Fin.elim0)))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ξ.bound i) :=
    Fin.cases input.2.2.1.1 (Fin.cases nt.1 (Fin.cases ng.1 (Fin.cases ni (Fin.cases nj (Fin.cases nk (fun i => i.elim0))))))
  intro p hp nz
  apply forces_countable_l od zf enum onto crossMaskLaw_m crossMaskLaw_m_freeClosed ξ names hp nz
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  have trace := gname_value_l zf od gs ng (val 2) e chk
  apply (crossMaskLaw_sat_l (atD Ω) (ezD gs).1 η).mpr
  change CrossMaskLaw_d (atD Ω) (η.bound 0) (η.bound 1) (η.bound 2) (η.bound 3) (η.bound 4) (η.bound 5)
  have eW : η.bound 3 = e W := qval_unique_l (val 3) (chk _ _ ci)
  have ex : η.bound 4 = e x := qval_unique_l (val 4) (chk _ _ cj)
  have ed : η.bound 5 = e d := qval_unique_l (val 5) (chk _ _ ck)
  rw [eW,ex,ed]
  intro r s xr ds
  have co := view Ω gs e chk inj full _ _ (val 0) (val 1)
  have oldCharge := read_charge Z od gs hb top e chk input.2.2.1 (val 0)
  have newCharge := read_charge Z od gs hb top e chk nt (val 1)
  have hx' := hom.function.output_mem_of_pairMember xx'
  obtain_dep ⟨u',_,xu'⟩ := oldCharge.1.choose_spec.2.2.2 _ ((image_member_l e inj full).mpr hx')
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (ezD gs).1
  have exu := (co _ _).mpr ⟨e x',(edge _ _ _).mp xx',xu'⟩
  have eq := newCharge.1.choose_spec.2.1.2 _ _ _ exu xr
  have h := masked_reading Z hw od gs hb top reg alg src masks qi ri input enum onto
    e chk inj full (val 0) hx' ay aw m (eq ▸ xu') ds
  have hits := trace_hit e trace inj full W
  exact ⟨fun h' => h.1 (hits.mp h'),fun h' => h.2 (mt hits.mpr h')⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

import Formalizations.UniversalNull.ForestRepresentation
import Formalizations.UniversalNull.ShiftedTrees

/-! A fixed regular open meeting one raw condition is predense over every other condition with the same first coordinate. -/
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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)
variable {G' Γ : M.Domain} (fam : Family_d pairs w P X F)
    (act : LabelAction_d pairs F Y O G' Γ)
    (read : ∀ φ h, ent φ h Γ ↔ M.mem φ F ∧ MountedMove_d pairs w P X v L d A T C g Y O φ h)
    (high : ∀ a, M.mem a s → ent a b R)

include hw py ord hd top names onto prodX id pool step dst fam act read high in
theoremₛ mounted_overlap (hx : M.mem x C) (hy : M.mem y C) (xp : KPair_d M x p r)
    (yp : KPair_d M y p l) (xE : M.mem x E) (inv : ∀ h, M.mem h G' → ent E E h) :
    ∃ u, M.mem u E ∧ ∃ t, Below_d M C K C t u ∧ ent t y K := by
  obtain ⟨hr,hp,xr⟩ := (two_step_mem_l step xp).mp hx
  obtain ⟨hl,_,yl⟩ := (two_step_mem_l step yp).mp hy
  obtain_dep ⟨Ω,bg,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2.1
  have gd := bg.upward _ _ gp hd (top p hp.1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf bg gd
  have ez := preserves_zfc_l ord Z bg
  obtain_dep ⟨B',va⟩ := name_value_l (R := L) (z := v) (U := Ω) names.1
  obtain_dep ⟨R',vt⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.1
  obtain_dep ⟨_,vj⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.2.1
  obtain_dep ⟨_,_,P',X',Q',S',power,sel,rel,bq,src,sys,_⟩ :=
    forest_values Z ord hd names Ω bg gd e chk _ _ _ va vt vj
  have up : ∀ a, (At Ω).mem a Q' → Entry_d (At Ω) a (e b) S' := by
    intro a ha
    obtain_dep ⟨i,hi,rfl⟩ := (full _ _).mp ((sel a).mp ha).1
    exact (rel _ _).mpr ⟨ha,bq,(image_entry_iff_l e inj full (KP.exists_pair kp) ez.1 _ _ _).mp (high i hi)⟩
  have nr : Name_d M v r := ⟨U,hr,step.closed⟩
  have nl : Name_d M v l := ⟨U,hl,step.closed⟩
  obtain_dep ⟨p',vr⟩ := name_value_l (R := L) (z := v) (U := Ω) nr
  obtain_dep ⟨q',vl⟩ := name_value_l (R := L) (z := v) (U := Ω) nl
  obtain_dep ⟨σ,hσ,slide⟩ := shift_trees Z hw py ez e inj full prodX power sys fam src up
    ((qval_mem_forcing_l ord zf bg vr va).mp ⟨p,gp,xr⟩) ((qval_mem_forcing_l ord zf bg vl va).mp ⟨p,gp,yl⟩)
  obtain_dep ⟨h,hh,sh⟩ := act.1.2.2 σ hσ
  obtain_dep ⟨_,H,one,diag⟩ := ((read _ _).mp sh).2
  have aut := forest_motion_aut Z ord hd top names enum onto one
  obtain_dep ⟨t₀,u,up₀,hu,rt⟩ :=
    image_in_pool_of_names Z enum onto ord top pool step aut names.1 names.2.1 hp.1 nr xr
  have xu : RandomInput.Match_d M v L C g H x u :=
    ⟨hx,hu,p,r,p,t₀,r,xp,up₀,(id _ _).mpr ⟨hp.1,rfl⟩,nmap_identity_l zf id nr,rt⟩
  have uE := (((diag.2.2 _ _).mp (inv h hh)).2.2 x u xu).mp xE
  obtain_dep ⟨t',vu⟩ := name_value_l (R := L) (z := v) (U := Ω)
    (show Name_d M v t₀ from ⟨U,((two_step_mem_l step up₀).mp hu).1,step.closed⟩)
  obtain_dep ⟨H',vh⟩ := name_value_l (R := L) (z := v) (U := Ω) one.1
  have motion := forest_motion_value Z ord one bg e chk va vt vh
  obtain ⟨_,ht,pt⟩ := (motion.2 p' t').mp ((rel_force_truth_l ord zf bg vr vu vh).mp ⟨p,gp,rt⟩)
  obtain_dep ⟨s',hs',st,sq⟩ := slide t' ht pt
  obtain_dep ⟨j,_,_,_,_,_,ju,jy⟩ := two_step_common_l ord zf bg step dst va vt
    hu hy up₀ yp gp gp vu vl hs' st sq
  exact ⟨u,uE,j,ju,jy.2.2⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation

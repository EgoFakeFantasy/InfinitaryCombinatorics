import Formalizations.UniversalNull.ForcedSampler

/-! Use the library's positive and negative decision tables of an actual
forcing name. The equality with the value is forced simultaneously for
all bits. No special presentation of the name is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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

open Guardrail.Prediction Insertion

section
variable (M : Structure.{u})
set_predicate BitValue_d / bitValue_m (G w H t) bound in M :=
  ⟪∀ i ∈ w, i ∈ t ↔ ∃ p ∈ G, entry_sat_l(i,p,H)⟫

set_predicate CodesName_d / codesName_m (w T R b t H) in M :=
  ⟪∃ a h v, gname_sat_l(T,b,a) ∧ check_sat_l(b,w,v) ∧ check_sat_l(b,H,h) ∧
    force_all_anchor_sat_l[⟨bitValue_m,bitValue_m_freeClosed⟩] (rowₛ[a,v,h,t],T,R,T)⟫
end

include Z in
theoremₛ generic_value {N : Structure.{u}} (Z' : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Ω : M.Domain → Prop} {G' : N.Domain}
    (gs : ∀ v, N.mem v G' ↔ ∃ p, Ω p ∧ e p = v) (i : M.Domain) :
    (∃ p, N.mem p G' ∧ Entry_d N (e i) p (e H)) ↔ ∃ p, Ω p ∧ ent i p H := by
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
  constructor
  · rintro ⟨a,ga,ia⟩
    obtain_dep ⟨p,gp,rfl⟩ := (gs a).mp ga
    exact ⟨p,gp,(edge i p H).mpr ia⟩
  rintro ⟨p,gp,ip⟩
  exact ⟨e p,(gs _).mpr ⟨p,gp,rfl⟩,(edge i p H).mp ip⟩

include Z in
theoremₛ template_bits (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ord : Cond_order_d M T R T) (hb : M.mem b T) (top : ∀ p, M.mem p T → ent p b R)
    (nt : Name_d M T t) (w : M.Domain) :
    ∃ H K, Decisions_d M w T R H K ∧ CodesName_d M w T R b t H := by
  obtain_dep ⟨H,K,bits,meaning⟩ := RowQuotient.name_bits Z ord w b t
  obtain_dep ⟨a,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨v,cv,nv,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf hb H
  refine ⟨H,K,from_bits bits,a,h,v,ng,cv,ch,?_⟩
  intro p hp nz
  apply forces_countable_l ord zf enum onto bitValue_m bitValue_m_freeClosed _
    (Fin.cases ng.1 (Fin.cases nv (Fin.cases nh (Fin.cases nt (fun i => i.elim0))))) hp nz
  intro Ω gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen gb
  have gs := gname_value_l zf ord gen ng (val 0) e chk
  have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w v cv)
  have eh : ξ.bound 2 = e H := qval_unique_l (val 2) (chk H h ch)
  apply (bitValue_sat_l _ ez.1 ξ).mpr
  change BitValue_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3)
  rw [ew,eh]
  intro j hj
  obtain_dep ⟨i,hi,rfl⟩ := (all w j).mp hj
  exact (meaning Ω gen gb e chk _ (val 3) i hi).1.trans
    (generic_value Z ez e inj all gs i).symm

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest

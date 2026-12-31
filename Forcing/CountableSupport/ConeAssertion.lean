import ConeContinuum
import ConeValues

/-! Force the numerical statements, with all parameters checked. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Submatrix
open Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
variable (hE : Extensional M) (ψ : BinarySchema 1) in
set_predicate ForcesValues_d / forcesValues_m (D V b c N L κ ρ) in M using hE, ψ :=
  ⟪∀ a n l s r, check_sat_l(b,c,a) → check_sat_l(b,N,n) → check_sat_l(b,L,l) →
    check_sat_l(b,κ,s) → check_sat_l(b,ρ,r) →
    force_all_anchor_sat_l[⟨values_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      values_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[r,s,l,n,a],D,V,D)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Continuum_d / continuum_m (w γ) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ ∃ Y, Formula.satisfies_isPowerSet_iff(Y,w) ∧
    Formula.satisfies_isCardinalOf_iff(γ,Y)⟫

variable (hE : Extensional M) in
set_predicate ForcesContinuum_d / forcesContinuum_m (D V b w γ) in M using hE :=
  ⟪∀ s r, check_sat_l(b,w,s) → check_sat_l(b,γ,r) →
    force_all_anchor_sat_l[⟨continuum_m (.bound 1) .newest,
      continuum_m_freeClosed _ _ rfl rfl⟩] (rowₛ[r,s],D,V,D)⟫

variable (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (hw : M.IsOmega w) (O : order D V D) (cc : Ccc_d M pairs w D V D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
include enum surj hw O cc hb top

theoremₛ forces_values {ψ : BinarySchema 1}
    (low : Target_d pairs w κ) (high : Target_d pairs w ρ)
    (h : Evidence_d pairs ψ D V b c N L κ ρ) :
    ForcesValues_d (M := M) ψ D V b c N L κ ρ := by
  intro a n l s r ca cn cl cs cr p hp ne
  have Z₀ := ZFC.models_zf_l Z
  have na := check_name_l M (check_range_l M Z₀) hb ca
  have nn := check_name_l M (check_range_l M Z₀) hb cn
  have nl := check_name_l M (check_range_l M Z₀) hb cl
  have ns := check_name_l M (check_range_l M Z₀) hb cs
  have nr := check_name_l M (check_range_l M Z₀) hb cr
  apply forces_countable_l O Z₀ enum surj
    (values_m ψ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (values_m_freeClosed ψ _ _ _ _ _ rfl rfl rfl rfl rfl)
    (⟨Surface.sp_cons r (Surface.sp_cons s (Surface.sp_cons l (Surface.sp_cons n
      (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩ : Env M 5)
    (Fin.cases nr (Fin.cases ns (Fin.cases nl (Fin.cases nn (Fin.cases na
      (fun i => Fin.elim0 i)))))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O Z₀ gen gb
  have en : ξ.bound 3 = e N := qval_unique_l (val 3) (chk N n cn)
  have el : ξ.bound 2 = e L := qval_unique_l (val 2) (chk L l cl)
  have es : ξ.bound 1 = e κ := qval_unique_l (val 1) (chk κ s cs)
  have er : ξ.bound 0 = e ρ := qval_unique_l (val 0) (chk ρ r cr)
  apply (values_sat_l (pairing ez) ψ ez.1 ξ (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).mpr
  change Values_d _ ψ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 4 = e c := qval_unique_l (val 4) (chk c a ca)
  rw [ea,en,el,es,er]
  exact read_evidence Z O gen e chk full inj ez hw cc gb top low high h

theoremₛ forces_continuum {ψ : BinarySchema 1} (ref : ReflexiveCode.{u} ψ)
    (inf : M.IsInfiniteCardinal pairs w γ) (cap : Capacity_d pairs w γ)
    (size : card D γ) (sn : card N w) (list : Climb_d pairs ψ w D V b c N γ) :
    ForcesContinuum_d (M := M) D V b w γ := by
  intro s r cs cr p hp ne
  have ns := check_name_l M (check_range_l M zf) hb cs
  have nr := check_name_l M (check_range_l M zf) hb cr
  apply forces_countable_l O zf enum surj (continuum_m (.bound 1) .newest)
    (continuum_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons r (Surface.sp_cons s Fin.elim0),fun _ => D⟩ : Env M 2)
    (Fin.cases nr (Fin.cases ns (fun i => Fin.elim0 i))) hp ne
  intro G gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O zf gen gb
  have es : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w s cs)
  have er : ξ.bound 0 = e γ := qval_unique_l (val 0) (chk γ r cr)
  apply (continuum_sat_l (pairing ez) ez.1 ξ (.bound 1) .newest).mpr
  change Continuum_d _ (ξ.bound 1) (ξ.bound 0)
  rw [es,er]
  obtain_dep ⟨Y,power⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  exact ⟨image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw,Y,power,
    exact_continuum Z O gen e chk full inj ez ref hw gb cc inf cap size sn list power⟩

end Submatrix
end InfinitaryCombinatorics.CountableSupport

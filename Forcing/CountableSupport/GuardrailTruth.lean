import GuardrailCommon

/-! The finite intersection test is exact in the object forcing language. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail
open Matrix Submatrix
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
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Chargeable_d / chargeable_m (w X L T G) in M using I₀ :=
  ⟪∃ U, Charged_d(w,X,L,T,G,U)⟫

set_predicate Truth_d / truth_m () in M using I₀ :=
  ⟪∀ w D V b X L T G a x l t, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Persistent_d(D,V,L) → Persistent_d(D,V,T) →
    gname_sat_l(D,b,G) → check_sat_l(b,w,a) → check_sat_l(b,X,x) →
    check_sat_l(b,L,l) → check_sat_l(b,T,t) →
    (Requests_d(w,D,V,X,L,T) ↔
    force_all_anchor_sat_l[⟨chargeable_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest,
      chargeable_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl⟩] (rowₛ[G,t,l,x,a],D,V,D))⟫
end

noncomputable def truth : Sentence := ⟨truth_m,truth_m_freeClosed⟩

/-- For persistent tables, the ground test is equivalent to
forcing the existence of one free ultrafilter for all active rows. -/
theoremₛ derives_truth : Derives ZFC truth := by
  apply Values.derive_on_countable_grounds
  intro N C enum surj η
  apply (truth_sat_l (pairing C) C.1 η).mpr
  intro w D V b X L T G a x l t hw O hb top dl dt gn ca cx cl ct
  have z := ZFC.models_zf_l C
  have name {v r} (c : Check_d N b v r) := check_name_l N (check_range_l N z) hb c
  let ρ : Env N 5 := ⟨Surface.sp_cons G (Surface.sp_cons t (Surface.sp_cons l
    (Surface.sp_cons x (Surface.sp_cons a Fin.elim0)))),fun _ => D⟩
  constructor
  · intro req p hp ne
    apply forces_countable_l O z enum surj
      (chargeable_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
      (chargeable_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ
      (Fin.cases gn.1 (Fin.cases (name ct) (Fin.cases (name cl) (Fin.cases (name cx)
        (Fin.cases (name ca) (fun i => Fin.elim0 i)))))) hp ne
    intro U gen gp ξ val
    have gb := gen.upward p b gp hb (top p hp)
    have ez := preserves_zfc_l O C gen
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O z gen gb
    have nat := image_omega_l (hEN := ez.1) e inj full z
      (internal_foundation_l O z gen) hw
      (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
    apply (chargeable_sat_l (pairing ez) ez.1 ξ
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mpr
    change Chargeable_d _ (ξ.bound 4) (ξ.bound 3) (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
    have ea : ξ.bound 4 = e w := qval_unique_l (val 4) (chk w a ca)
    have ex : ξ.bound 3 = e X := qval_unique_l (val 3) (chk X x cx)
    have el : ξ.bound 2 = e L := qval_unique_l (val 2) (chk L l cl)
    have et : ξ.bound 1 = e T := qval_unique_l (val 1) (chk T t ct)
    rw [ea,ex,el,et]
    exact charge_generic C ez e inj full O gen (gname_value_l z O gen gn (val 0) e chk) hw nat req
  intro forced
  refine ⟨dl,dt,?_⟩
  intro A ax fa p hp active n hn
  obtain_dep ⟨U,gen,gp⟩ := internal_generic_l O enum surj hp (nz C hp)
  have ez := preserves_zfc_l O C gen
  have gb := gen.upward p b gp hb (top p hp)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O z gen gb
  obtain_dep ⟨F,vf⟩ := name_value_l (R := V) (z := D) (U := U) gn.1
  let ξ : Env (extension_l N z D V D U) 5 := ⟨Surface.sp_cons F (Surface.sp_cons (e T)
    (Surface.sp_cons (e L) (Surface.sp_cons (e X) (Surface.sp_cons (e w) Fin.elim0)))),
    fun _ => e D⟩
  have sat := (forcing_closed_truth_l z O gen
    (chargeable_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
    (chargeable_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ ξ
    (Fin.cases vf (Fin.cases (chk T t ct) (Fin.cases (chk L l cl) (Fin.cases (chk X x cx)
      (Fin.cases (chk w a ca) (fun i => Fin.elim0 i))))))).mp
      ⟨p,gp,forced p hp (nz C hp)⟩
  obtain_dep ⟨J,charged⟩ := (chargeable_sat_l (pairing ez) ez.1 ξ
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  have nat := image_omega_l (hEN := ez.1) e inj full z
    (internal_foundation_l O z gen) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) Y (e w))
  obtain_dep ⟨k,hk,nk,_,s,gs,sp,all⟩ := synchronize_at C ez e inj full O gen
    (gname_value_l z O gen gn vf e chk) nat charged ax fa dt gp active charged.1.1.2.1 hn
  exact ⟨s,(gen.proper s gs).1,sp,k,hk,nk,all⟩

end Guardrail
end InfinitaryCombinatorics.CountableSupport

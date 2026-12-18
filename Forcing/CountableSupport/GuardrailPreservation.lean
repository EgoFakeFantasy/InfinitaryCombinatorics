import GuardrailTails

/-! Fréchet–Knaster preserves linear cofinal unboundedness for eventual domination. -/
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
/-- The checked list still escapes every real in the extension. -/
theoremₛ preserves (hw : M.IsOmega w) (t : Target_d pairs w κ) (O : order D V D)
    (dense : Dense_set_d M D V D E) (kn : Knaster_d pairs w κ D V E)
    (esc : Escapes_d pairs w κ f) (gen : Generic_d M D V D Ω) (gb : Ω b)
    (e : M.Domain → (large).Domain)
    (chk : ∀ v r, Check_d M b v r → Qval_d M D V D Ω r (e v))
    (full : ∀ v y, y ∈ e v ↔ ∃ x, M.mem x v ∧ e x = y)
    (inj : Function.Injective e) (ez : (large).Models ZFC) :
    Escapes_d (pairing ez) (e w) (e κ) (e f) := by
  obtain_dep ⟨X,fn⟩ := esc.1.1
  refine ⟨⟨⟨e X,image_function_l e inj full fn⟩,?_⟩,fun y fy => ?_⟩
  · intro a g ag
    obtain_dep ⟨i,r,ir,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ag
    exact image_function_l e inj full (esc.1.2 i r ir)
  obtain_dep ⟨s,_,val⟩ := value_name_l (M := M) (B := D) (R := V) (z := D) (U := Ω) y
  obtain_dep ⟨a,ha,later⟩ := name_tail Z hw t O dense kn esc b s
  refine ⟨e a,(image_member_l e inj full).mpr ha,?_⟩
  intro i hi ai g ig
  obtain_dep ⟨j,r,jr,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full ig
  exact later j ((image_member_l e inj full).mp hi) ((image_member_l e inj full).mp ai) r jr
    Ω gen gb ez e chk full inj y val fy

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Preservation_d / preservation_m () in M using I₀ :=
  ⟪∀ w κ f D V b E a t s, Formula.satisfies_isOmega_iff(w) → Target_d(w,κ) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    dense_set_sat_l(D,V,D,E) → Knaster_d(w,κ,D,V,E) → Escapes_d(w,κ,f) →
    check_sat_l(b,w,a) → check_sat_l(b,κ,t) → check_sat_l(b,f,s) →
    force_all_anchor_sat_l[⟨escapes_m (.bound 2) (.bound 1) .newest,
      escapes_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[s,t,a],D,V,D)⟫

noncomputable def preservation : Sentence := ⟨preservation_m,preservation_m_freeClosed⟩

theoremₛ derives_preservation : Derives ZFC preservation := by
  apply Values.derive_on_countable_grounds
  intro N C enum surj η
  apply (preservation_sat_l (pairing C) C.1 η).mpr
  intro w κ f D V b E a t s hw k O hb top dense kn esc ca ct cs p hp ne
  have z := ZFC.models_zf_l C
  have name {v r} (c : Check_d N b v r) := check_name_l N (check_range_l N z) hb c
  let ρ : Env N 3 := ⟨Surface.sp_cons s (Surface.sp_cons t (Surface.sp_cons a Fin.elim0)),fun _ => D⟩
  apply forces_countable_l O z enum surj (escapes_m (.bound 2) (.bound 1) .newest)
    (escapes_m_freeClosed _ _ _ rfl rfl rfl) ρ
    (Fin.cases (name cs) (Fin.cases (name ct) (Fin.cases (name ca) (fun i => Fin.elim0 i)))) hp ne
  intro U gen gp ξ val
  have gb := gen.upward p b gp hb (top p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l O z gen gb
  apply (escapes_sat_l (pairing ez) ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change Escapes_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  have ea : ξ.bound 2 = e w := qval_unique_l (val 2) (chk w a ca)
  have et : ξ.bound 1 = e κ := qval_unique_l (val 1) (chk κ t ct)
  have es : ξ.bound 0 = e f := qval_unique_l (val 0) (chk f s cs)
  rw [ea,et,es]
  exact preserves C hw k O dense kn esc gen gb e chk full inj ez

end Guardrail
end InfinitaryCombinatorics.CountableSupport

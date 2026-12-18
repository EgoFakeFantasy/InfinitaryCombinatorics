import CenteredLimit
import SlalomNoCohen
import WeakSentence

/-! No random real over the ground after σ-centered forcing, as an object theorem. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Centered
open Bounding
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j o α β δ γ κ τ σ θ ν ρ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (J : kpair_convention_l.Interpretation M)

set_predicate Forecast_d / forecast_m (w E Y) in M using J :=
  ⟪(∀ x, x ⊆ w → ∃ g ∈ Y, prefixHit_sat_l(w,E,g,x)) ∧ covered_sat_l(w,Y)⟫

set_predicate NoRandom_d / noRandom_m () bound in M using J :=
  ⟪∀ w B E Y D V b d t z, Formula.satisfies_isOmega_iff(w) →
    (∀ u, u ∈ B ↔ u ⊆ w ∧ finite_sat_l(w,u)) →
    Formula.satisfies_isInjectionFromTo_iff(E,B,w) → Narrow.setOfReals_sat_l(w,Y) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    sigma_sat_l(w,D,V) → check_sat_l(b,w,d) → check_sat_l(b,E,t) → check_sat_l(b,Y,z) →
    force_all_anchor_sat_l[⟨forecast_m (.bound 2) (.bound 1) .newest,
      forecast_m_freeClosed _ _ _ rfl rfl rfl⟩] (rowₛ[z,t,d],D,V,D)⟫
end

noncomputable def noRandom : Sentence := ⟨noRandom_m,noRandom_m_freeClosed⟩

/-- Every new real passes a geometric null test coded by a ground
function, for any fixed ground numbering of finite words. -/
theoremₛ derives_noRandom : Derives ZFC noRandom := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (noRandom_sat_l (pairing C) C.1 η).mpr
  intro w B E Y D V b d t z hw blocks names stock O base top cover cd ct cz p hp nz
  have Z₀ := ZFC.models_zf_l C
  have nd := check_name_l N (check_range_l N Z₀) base cd
  have nt := check_name_l N (check_range_l N Z₀) base ct
  have ny := check_name_l N (check_range_l N Z₀) base cz
  apply forces_countable_l O Z₀ enum onto (forecast_m (.bound 2) (.bound 1) .newest)
    (forecast_m_freeClosed _ _ _ rfl rfl rfl)
    (⟨Surface.sp_cons z (Surface.sp_cons t (Surface.sp_cons d Fin.elim0)),fun _ => D⟩ : Env N 3)
    (Fin.cases ny (Fin.cases nt (Fin.cases nd (fun i => Fin.elim0 i)))) hp nz
  intro G gen gp ξ val
  have gb := gen.upward p b gp base (top p hp)
  have ez := preserves_zfc_l O C gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O Z₀ gen gb
  have nat := image_omega_l (hEN := ez.1) e inj all Z₀
    (internal_foundation_l O Z₀ gen) hw
    (fun A => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) A (e w))
  have ew : ξ.bound 2 = e w := qval_unique_l (val 2) (chk w d cd)
  have ee : ξ.bound 1 = e E := qval_unique_l (val 1) (chk E t ct)
  have ey : ξ.bound 0 = e Y := qval_unique_l (val 0) (chk Y z cz)
  have guess := predict C hw O cover gen gb ez e chk all inj nat blocks names
  apply (forecast_sat_l (pairing ez) ez.1 ξ (.bound 2) (.bound 1) .newest).mpr
  change Forecast_d _ (ξ.bound 2) (ξ.bound 1) (ξ.bound 0)
  rw [ew,ee,ey]
  refine ⟨?_,covered C ez e inj all nat stock names (fun x _ => guess x)⟩
  intro x _
  obtain_dep ⟨g,fg,hit⟩ := guess x
  exact ⟨e g,(image_member_l e inj all).mpr ((stock g).mpr fg),hit⟩

end Centered
end InfinitaryCombinatorics.CountableSupport

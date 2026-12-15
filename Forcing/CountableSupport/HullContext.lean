import HullFit

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω χ H N P x y z t : M.Domain}

theorem inside_triple (hull : Hsub_d pairs ω χ H N) (closed : PairClosed M P)
    (hx : Inside M P N x) (hy : Inside M P N y) (hz : Inside M P N z) :
    ∃ t, Inside M P N t ∧ Triple_d M t x y z := by
  obtain_dep ⟨a, ca⟩ := (pairs).total y z
  obtain_dep ⟨b, cb⟩ := (pairs).total x a
  exact ⟨b, Inside.pair Z hull closed hx (Inside.pair Z hull closed hy hz ca) cb, a, ca, cb⟩

theorem image_triple {E : Structure.{u}} (e : M.Domain → E.Domain)
    (full : ∀ a w, E.mem w (e a) ↔ ∃ x, M.mem x a ∧ e x = w) (h : Triple_d M t x y z) :
    Triple_d E (e t) (e x) (e y) (e z) := by
  obtain_dep ⟨a, ha, ca⟩ := h
  exact ⟨e a, image_kpair_l e full ha, image_kpair_l e full ca⟩

/- Fixed parameters shared by both maximum-principle applications. -/
variable (M : Structure.{u}) in
set_predicate Context_d / context_m (a A B C S D V H J p) in M :=
  ⟪∃ x y z, triple_sat_l(a, x, y, z) ∧ triple_sat_l(x, A, B, C) ∧
    triple_sat_l(y, S, D, V) ∧ triple_sat_l(z, H, J, p)⟫

variable {A B C S D V J p a : M.Domain}

theorem inside_context {I} (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M P)
    (ha : Inside M P N A) (hb : Inside M P N B) (hc : Inside M P N C)
    (hs : Inside M P N S) (hd : Inside M P N D) (hv : Inside M P N V)
    (hh : Inside M P N H) (hj : Inside M P N J) (hp : Inside M P N p) :
    ∃ a, Inside M P N a ∧ Context_d M a A B C S D V H J p := by
  obtain_dep ⟨x, ix, cx⟩ := inside_triple Z hull closed ha hb hc
  obtain_dep ⟨y, iy, cy⟩ := inside_triple Z hull closed hs hd hv
  obtain_dep ⟨z, iz, cz⟩ := inside_triple Z hull closed hh hj hp
  obtain_dep ⟨r, ir, cr⟩ := inside_triple Z hull closed ix iy iz
  exact ⟨r, ir, x, y, z, cr, cx, cy, cz⟩

theorem image_context {E : Structure.{u}} (e : M.Domain → E.Domain)
    (full : ∀ a w, E.mem w (e a) ↔ ∃ x, M.mem x a ∧ e x = w)
    (h : Context_d M a A B C S D V H J p) :
    Context_d E (e a) (e A) (e B) (e C) (e S) (e D) (e V) (e H) (e J) (e p) := by
  obtain_dep ⟨x, y, z, hr, hx, hy, hz⟩ := h
  exact ⟨e x, e y, e z, image_triple e full hr, image_triple e full hx,
    image_triple e full hy, image_triple e full hz⟩

theorem context_coords {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉}
    (h : Context_d M a A B C S D V H J p) (k : Context_d M a a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉) :
    A = a₁ ∧ B = a₂ ∧ C = a₃ ∧ S = a₄ ∧ D = a₅ ∧ V = a₆ ∧ H = a₇ ∧ J = a₈ ∧ p = a₉ := by
  obtain_dep ⟨x, y, z, hr, hx, hy, hz⟩ := h
  obtain_dep ⟨u, v, w, kr, ku, kv, kw⟩ := k
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hr kr
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hx ku
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hy kv
  obtain ⟨rfl, rfl, rfl⟩ := triple_inj_l M hz kw
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

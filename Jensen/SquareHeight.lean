import SquareOrdinal

/-! # The successor computed by L, seen in the ambient model

The inner Hartogs calculation can be expressed without relativizing
an ambient cardinal symbol. Restrict the injection witnesses to L.
The absolute part is the bounded test for a fixed graph. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {ω κ θ δ S F : M.Domain}

section
variable (K : M.Models KP)

set_predicate InnerNext_d / innerNext_m (κ δ) in M using (kp_pair_l K), K, K.1 :=
  ⟪Formula.satisfies_isOrdinal_iff(δ) ∧ ∀ a, Formula.satisfies_isOrdinal_iff(a) → (a ∈ δ ↔
    ∃ f, l_sat_l(f) ∧ Formula.satisfies_isInjectionFromTo_iff(f,a,κ))⟫

set_predicate InnerSystem_d / innerSystem_m (κ δ) in M using K, K.1 :=
  ⟪∃ S, limits_sat(δ,S) ∧ ∃ F, l_sat_l(F) ∧ system_sat(κ,δ,S,F)⟫
end

abbrev innerModel (Z : M.Models ZF) := l_model_l (ZF.models_kpi_l Z)

theoremₛ full_inner (Z : M.Models ZF) (a : (innerModel Z).Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ x, (innerModel Z).mem x a ∧ x.val = y :=
  ⟨fun h => ⟨⟨y,l_transitive_l (ZF.models_kpi_l Z) a.property h⟩,h,rfl⟩,
    by rintro ⟨x,m,rfl⟩; exact m⟩

theoremₛ inner_injection_iff (Z : M.Models ZF) (A B f : (innerModel Z).Domain) :
    (innerModel Z).IsSetInjectionFromTo (pairs (l_model_zf_l Z)) f A B ↔
      M.IsSetInjectionFromTo (pairs Z) f.val A.val B.val := by
  let ρ : Env (innerModel Z) 3 := (((jh_env_l B).push B).push A).push f
  exact (injection_sat (ZF.modelsKP (l_model_zf_l Z)) ρ).symm.trans
    ((l_model_delta_l (ZF.models_kpi_l Z) injectionQuery.delta0 ρ).trans
      (injection_sat (ZF.modelsKP Z) _))

theoremₛ innerNext_iff (Z : M.Models ZF) (k d : (innerModel Z).Domain) :
    InnerNext_d (ZF.modelsKP Z) k.val d.val ↔
      (innerModel Z).IsHartogsNumber (pairs (l_model_zf_l Z)) d k := by
  let W := ZF.models_kpi_l Z
  constructor
  · rintro ⟨do',u⟩
    refine ⟨(l_ordinal_iff_l W d).mpr do',fun a ao => ?_⟩
    refine (u a.val ((l_ordinal_iff_l W a).mp ao)).trans ⟨?_,?_⟩
    · rintro ⟨f,l,h⟩
      exact ⟨⟨f,l⟩,(inner_injection_iff Z a k ⟨f,l⟩).mpr h⟩
    rintro ⟨f,h⟩
    exact ⟨f.val,f.property,(inner_injection_iff Z a k f).mp h⟩
  intro h
  refine ⟨(l_ordinal_iff_l W d).mp h.1,fun a ao => ?_⟩
  let b : (innerModel Z).Domain := ⟨a,l_ordinal_l W ao⟩
  refine (h.2 b ((l_ordinal_iff_l W b).mpr ao)).trans ⟨?_,?_⟩
  · rintro ⟨f,i⟩
    exact ⟨f.val,f.property,(inner_injection_iff Z b k f).mp i⟩
  rintro ⟨f,l,i⟩
  exact ⟨⟨f,l⟩,(inner_injection_iff Z b k ⟨f,l⟩).mpr i⟩

theoremₛ InnerNext_d.unique (Z : M.Models ZF) {β}
    (d : InnerNext_d (ZF.modelsKP Z) κ δ) (t : InnerNext_d (ZF.modelsKP Z) κ β) : δ = β :=
  Z.1.eq_of_same_members _ _ fun a =>
    ⟨fun m => (t.2 a (d.1.mem m)).mpr ((d.2 a (d.1.mem m)).mp m),
      fun m => (d.2 a (t.1.mem m)).mpr ((t.2 a (t.1.mem m)).mp m)⟩

theoremₛ InnerNext_d.no_injection (Z : M.Models ZF) (d : InnerNext_d (ZF.modelsKP Z) κ δ)
    (f : M.Domain) (i : M.IsSetInjectionFromTo (pairs Z) f δ κ) : ¬ L_d f :=
  fun l => KP.mem_irrefl_d (ZF.modelsKP Z) δ ((d.2 δ d.1).mpr ⟨f,l,i⟩)

theoremₛ InnerNext_d.compare (Z : M.Models ZF) (d : InnerNext_d (ZF.modelsKP Z) κ δ)
    (kd : M.mem κ δ) (t : M.IsHartogsNumber (pairs Z) θ κ) :
    δ = θ ∨ (M.mem δ θ ∧ M.Equinumerous (pairs Z) δ κ) := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) d.1 t.1 with e|l|l
  · exact .inl e
  · exact .inr ⟨l,ZF.equinumerous_of_cardinalLessOrEqual Z (pairs Z) ((t.2 _ d.1).mp l)
      (ZF.exists_inclusionInjection Z (pairs Z) (d.1.transitive _ kd))⟩
  obtain ⟨f,_,i⟩ := (d.2 θ t.1).mp l
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) θ ((t.2 _ t.1).mpr ⟨f,i⟩)).elim

end InfinitaryCombinatorics.Jensen.Square

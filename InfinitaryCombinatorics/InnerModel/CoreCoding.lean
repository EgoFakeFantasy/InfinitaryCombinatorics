import SquareInheritance
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNumeric
import YesMetaZFC.SetTheory.InnerModel.OrdinalPresentation
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # From agreement on subsets to agreement on small transitive sets

Code the membership matrix of a transitive set in K on a subset of a.
Number pairs by an injection of L. Both the domain and the matrix can
then be recovered in L from subsets of a. This argument uses ZF only
and requires no comparison of the successors of a.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC.SetTheory.Internal
universe v

section
variable {N : Structure.{v}} (p : M.Models KP) (q : N.Models KP)
  (e : M.Domain → N.Domain) (inj : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
include p q inj full

theoremₛ transportEntry (x y f : M.Domain) :
    Rd_entry_d x y f ↔ Rd_entry_d (e x) (e y) (e f) := by
  transferₛ via e

theoremₛ transportProduct {A B P : M.Domain} (prod : M.IsCartesianProduct (kp_pair_l p) P A B) :
    N.IsCartesianProduct (kp_pair_l q) (e P) (e A) (e B) := by
  intro z
  constructor
  · intro zp
    obtain_dep ⟨w, wp, rfl⟩ := (full P z).mp zp
    obtain_dep ⟨x, xa, y, yb, xy⟩ := (prod w).mp wp
    exact ⟨_, (KP.kp_mem_image_l e inj full).mpr xa, _, (KP.kp_mem_image_l e inj full).mpr yb,
      (KP.kp_code_image_l p q e inj full).mpr xy⟩
  · rintro ⟨x, xa, y, yb, xy⟩
    obtain_dep ⟨a, ha, rfl⟩ := (full A x).mp xa
    obtain_dep ⟨b, hb, rfl⟩ := (full B y).mp yb
    obtain_dep ⟨w, ab⟩ := (kp_pair_l p).total a b
    exact (full P z).mpr ⟨w, (prod w).mpr ⟨a, ha, b, hb, ab⟩,
      kpair_unique_l N q.1 ((KP.kp_code_image_l p q e inj full).mpr ab) xy⟩

end

section
variable (p : M.Models KP)

set_predicate CorePowerAgreement / corePowerAgreement_m (w a) in M using p, p.1 :=
  ⟪∀ X, Dj_core_d(w,X) → X ⊆ a → l_sat_l(X)⟫

end

variable (Z : M.Models ZF) {w a : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "L" => innerModel Z
local_alias "W" => l_model_zf_l Z
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : L.Domain → M.Domain)

theoremₛ cartesianSquare_in_L (hw : M.IsOmega w) (wa : M.mem w a) (ca : M.IsCardinal I a) :
    ∃ Q f : L.Domain, M.IsCartesianProduct I Q.val a a ∧ M.IsSetInjectionFromTo I f.val Q.val a := by
  let b : L.Domain := ⟨a, l_ordinal_l (ZF.models_kpi_l Z) ca.1⟩
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have cb := KP.kp_cardinal_reflect_l l k e inj (full_inner Z) (a := b) ca
  obtainₛ o, ho := ⟪ωₛ[L]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e inj (full_inner Z) ho hw
  have ob : L.mem o b := show M.mem o.val a from eq.symm ▸ wa
  have inf : L.IsInfiniteCardinal J o b :=
    ⟨cb, ZF.exists_inclusionInjection W J (cb.1.transitive _ ob)⟩
  obtainₛ Q, prod := ⟪b × b⟫ using J via W
  have refl : L.CardinalLessOrEqual J b b := ZF.exists_inclusionInjection W J (fun _ h => h)
  obtain_dep ⟨f, fn⟩ := ZF.infinite_product_l J W ho inf refl refl prod
  exact ⟨Q, f, transportProduct l k e inj (full_inner Z) prod,
    KP.kp_injection_image_l l k e inj (full_inner Z) fn⟩

variable (hw : M.IsOmega w)
local_alias "D" => dj_core_model_l Z w
local_alias "U" => dj_core_zf_l Z hw
local_alias "d" => ZF.modelsKP U
local_alias "j" => (Subtype.val : D.Domain → M.Domain)

include hw in
theoremₛ CorePowerAgreement.reflect {B f : L.Domain} {X : M.Domain}
    (agree : CorePowerAgreement k w a) (oa : M.IsOrdinal a)
    (fn : M.IsSetInjectionFromTo I f.val B.val a) (cx : Dj_core_d k w X)
    (sub : M.MemberSubset X B.val) : L_d X := by
  let b : D.Domain := ⟨a, dj_core_ordinal_l Z _ oa⟩
  let g : D.Domain := ⟨f.val, dj_core_of_single_l Z (.inl f.property)⟩
  let u : D.Domain := ⟨X, cx⟩
  have im := dj_core_inner_l Z w
  have zd : D.Models ZF := U
  obtainₛ S, code := ⟪y ∈ b | ∃ x ∈ u, rd_entry0_sat_l(x,y,g)⟫ via zd
  have sa : M.MemberSubset S.val a := fun y sy =>
    ((code ⟨y, S.property.transitive_l Z sy⟩).mp sy).1
  let r : L.Domain := ⟨S.val, agree S.val S.property sa⟩
  have zl : L.Models ZF := W
  obtainₛ T, read := ⟪x ∈ B | ∃ y ∈ r, rd_entry0_sat_l(x,y,f)⟫ via zl
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  suffices eq : T.val = X from eq ▸ T.property
  apply Z.1.eq_of_same_members
  intro x
  constructor
  · intro xt
    let x' : L.Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) T.property xt⟩
    obtain_dep ⟨_, y, yr, xy⟩ := (read x').mp xt
    let v : D.Domain := ⟨y.val, S.property.transitive_l Z yr⟩
    obtain_dep ⟨_, z, zu, zy⟩ := (code v).mp yr
    have eq := fn.2 x z.val y.val ((transportEntry l k e inj (full_inner Z) x' y f).mp xy)
      ((transportEntry d k j im.inj im.full z v g).mp zy)
    exact eq.symm ▸ (show M.mem z.val X from zu)
  · intro xu
    have xb := sub x xu
    let x' : L.Domain := ⟨x, l_transitive_l (ZF.models_kpi_l Z) B.property xb⟩
    let z : D.Domain := ⟨x, cx.transitive_l Z xu⟩
    obtain_dep ⟨y, ya, xy⟩ := fn.1.2.2 x xb
    let v : D.Domain := ⟨y, b.property.transitive_l Z ya⟩
    have ys := (code v).mpr ⟨ya, z, xu, (transportEntry d k j im.inj im.full z v g).mpr xy⟩
    let y' : L.Domain := ⟨y, l_transitive_l (ZF.models_kpi_l Z) r.property ys⟩
    exact (read x').mpr ⟨xb, y', ys, (transportEntry l k e inj (full_inner Z) x' y' f).mpr xy⟩

include Z in
/-- Collapse the same well-founded relation in L. We only use internal
well-foundedness as reflected along the constructible inclusion. -/
theoremₛ transitive_of_constructible_matrix {S R T g : M.Domain}
    (ls : L_d S) (lr : L_d R) (iso : Wc_iso_d S R T g) : L_d T := by
  have map : Wc_map_d S R T g := by
    refine ⟨iso.transitive, iso.function, iso.onto, ?_⟩
    intro a ha x hx ax y hy
    constructor
    · intro yx
      obtain_dep ⟨b, hb, by'⟩ := iso.onto y hy
      exact ⟨b, hb, (iso.member b hb a ha y hy x hx by' ax).mpr yx, by'⟩
    · rintro ⟨b, hb, ba, by'⟩
      exact (iso.member b hb a ha y hy x hx by' ax).mp ba
  obtain_dep ⟨t, eq⟩ := wc_recover_l W Z e (fun _ _ h => Subtype.ext h) (full_inner Z)
    (a := ⟨S, ls⟩) (R := ⟨R, lr⟩) map
  exact eq ▸ t.property

include hw in
theoremₛ CorePowerAgreement.transitive {T : M.Domain}
    (agree : CorePowerAgreement k w a) (wa : M.mem w a) (ca : M.IsCardinal I a)
    (tr : M.TransitiveSet T) (sm : Dj_small_d k w a T) : L_d T := by
  let b : D.Domain := ⟨a, dj_core_ordinal_l Z _ ca.1⟩
  obtain_dep ⟨Q, f, prod, num⟩ := cartesianSquare_in_L Z hw wa ca
  obtain_dep ⟨S, R, g, cs, cr, _, sub, rel, iso⟩ :=
    Dj_small_d.numeric_l Z hw (d := b) prod tr sm
  exact transitive_of_constructible_matrix Z (agree S cs sub)
    (agree.reflect Z hw ca.1 (B := Q) (f := f) num cr rel) iso

end InfinitaryCombinatorics.DoddJensen

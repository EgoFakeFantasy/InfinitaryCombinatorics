import Formalizations.MeetingMADNegativeInner.NativeRandomPoset

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w P C R J X K W : M.Domain}

variable (M : Structure.{u}) in
set_predicate RandomTailAvoid_d / randomTailAvoid_m (w J X q) in M :=
  ⟪∃ a ∈ w, ∀ x ∈ q, ¬traceLateHit_sat_l(w,J,X,a,x)⟫

/-- A positive measurable condition can avoid a literal tail open of
any checked dyadic-small set. A sufficiently small tail cannot cover
it modulo null. -/
theoremₛ native_random_tail_strengthen (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J)
    (pos : NativeRandomPoset_d pairs w P C R) (small : DyadicSmall_d pairs w K W X)
    {p} (hp : M.mem p C) :
    ∃ q, M.mem q C ∧ M.MemberSubset q p ∧ RandomTailAvoid_d M w J X q := by
  classical
  obtain ⟨pm,pn⟩ := (pos.1 p).mp hp
  have bad : ∃ k, M.mem k w ∧ ¬CantorMass.Bound_d pairs w P k p := by
    apply Classical.byContradiction
    intro no
    apply pn
    apply (CantorMass.null_iff_bound Z hw power pm.1).mpr
    intro k hk
    exact Classical.byContradiction (fun h => no ⟨k,hk,h⟩)
  obtain_dep ⟨k,hk,no⟩ := bad
  obtain_dep ⟨a,aw,U,tail,op,light⟩ := trace_small_open_tail Z hw power grid book small hk
  obtainₛ q,law := ⟪x ∈ p | x ∉ U⟫
  have qm := CantorMass.meas_diff Z hw power pm (CantorMass.meas_open Z hw power op) law
  have qn : ¬CantorMass.Null_d pairs w P q := by
    intro h
    apply no
    intro j hj
    obtain_dep ⟨V,Vop,Vlight,qV⟩ := h.2 j hj
    exact ⟨V,U,⟨Vop,Vlight⟩,⟨op,light⟩,fun x xp nx =>
      Classical.byContradiction (fun xU => nx (qV x ((law x).mpr ⟨xp,xU⟩)))⟩
  exact ⟨q,(pos.1 q).mpr ⟨qm,qn⟩,fun x hx => ((law x).mp hx).1,
    a,aw,fun x hx ht => ((law x).mp hx).2 ((tail x).mpr ⟨qm.1 x hx,ht⟩)⟩

theorem native_random_tail_dense (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J)
    (pos : NativeRandomPoset_d pairs w P C R) (small : DyadicSmall_d pairs w K W X)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G) :
    ∃ q, G q ∧ RandomTailAvoid_d M w J X q := by
  let ρ := (((Definable.nilEnv w).push w).push J).push X
  let φ : UnarySchema 3 := {code := closedₛ randomTailAvoid_m (.bound 3) (.bound 2) (.bound 1) .newest}
  have read q : φ.denote ρ q ↔ RandomTailAvoid_d M w J X q :=
    readₛ randomTailAvoid_sat_l M Z.1 (ρ.push q) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices H : ∃ q, G q ∧ φ.denote ρ q from by
    obtain_dep ⟨q,gq,h⟩ := H
    exact ⟨q,gq,(read q).mp h⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,qc,sub,law⟩ := native_random_tail_strengthen Z hw power grid book pos small hp
  exact ⟨q,qc,(pos.2 q p).mpr ⟨qc,hp,sub⟩,(read q).mpr law⟩

/-- Read the genuine generic bit set in the quotient from the actual
represented filter. Every checked finite prefix decision is obeyed. -/
theorem native_random_real {N : Structure.{u}} (nz : N.Models ZFC)
    (hw : M.IsOmega w) (pos : NativeRandomPoset_d pairs w P C R)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {H : N.Domain} (actual : ∀ q, N.mem q H ↔ ∃ p, G p ∧ e p = q) :
    ∃ x, N.MemberSubset x (e w) ∧
      ∀ q n t, G q → M.mem n w → M.MemberSubset t n →
        (∀ y, M.mem y q → CantorMass.Agree_d M n t y) →
        CantorMass.Agree_d N (e n) (e t) x := by
  obtainₛ x,law := ⟪i ∈ e w | ∃ q ∈ H, ∀ y ∈ q, i ∈ y⟫
  refine ⟨x,fun i hi => ((law i).mp hi).1,?_⟩
  intro q n t qG nw tn dec i in'
  obtain ⟨i₀,in₀,rfl⟩ := (full n i).mp in'
  have mem {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  constructor
  · intro it
    have iw := (hw.isOrdinal kp).transitive n nw i₀ in₀
    refine (law (e i₀)).mpr ⟨mem.mpr iw,e q,(actual (e q)).mpr ⟨q,qG,rfl⟩,?_⟩
    intro y yq
    obtain ⟨y₀,yq₀,rfl⟩ := (full q y).mp yq
    exact mem.mpr ((dec y₀ yq₀ i₀ in₀).mp (mem.mp it))
  · intro ix
    obtain_dep ⟨_,p,pH,all⟩ := (law (e i₀)).mp ix
    obtain ⟨p₀,pG,rfl⟩ := (actual p).mp pH
    obtain_dep ⟨r,rG,rq,rp⟩ := gen.directed q p₀ qG pG
    obtain_dep ⟨y,yr⟩ := native_random_nonempty Z pos hw (gen.proper r rG).1
    have yq := ((pos.2 r q).mp rq).2.2 y yr
    have yp := ((pos.2 r p₀).mp rp).2.2 y yr
    exact mem.mpr ((dec y yq i₀ in₀).mpr (mem.mp (all (e y) (mem.mpr yp))))

/-- The bit real is made in the actual random extension. -/
theorem native_random_real_in_extension
    (hw : M.IsOmega w) (pos : NativeRandomPoset_d pairs w P C R)
    (O : Cond_order_d M C R C) {G : M.Domain → Prop} (gen : Generic_d M C R C G)
    {b} (hb : G b)
    (nz : (extension_l M zf C R C G).Models ZFC)
    (e : M.Domain → (extension_l M zf C R C G).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M C R C G s (e a))
    (inj : Function.Injective e)
    (full : ∀ a y, (extension_l M zf C R C G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) :
    ∃ x, (extension_l M zf C R C G).MemberSubset x (e w) ∧
      ∀ q n t, G q → M.mem n w → M.MemberSubset t n →
        (∀ y, M.mem y q → CantorMass.Agree_d M n t y) →
        CantorMass.Agree_d (extension_l M zf C R C G) (e n) (e t) x := by
  have ground a : Gval_d M C R C G a (e a) :=
    (gval_check_map_l O zf gen hb e chk a (e a)).mpr rfl
  obtain_dep ⟨H,actual,_⟩ := gen.value_set_l zf O e ground
  exact native_random_real Z nz hw pos e inj full gen actual

#print axioms native_random_tail_dense
#print axioms native_random_real
#print axioms native_random_real_in_extension
end Formalizations.MeetingMADNegativeInner
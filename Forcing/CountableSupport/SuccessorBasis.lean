import TwoBasis

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω κ P δ F K b α D V : M.Domain} {ρ : Env M 0} {φ : UnarySchema 2}

/-- The size comparison is in the factor's own model. -/
def RealSized (φ : UnarySchema 2) : Prop :=
  ∀ (N : Structure.{u}) (z : N.Models ZFC) (η : Env N 3), Formula.satisfies η φ.code.erase →
    ∀ w H k, N.IsOmega w → N.IsPowerSetOf H w → N.IsInfiniteCardinal (pairing z) w k →
      N.CardinalLessOrEqual (pairing z) H k → N.CardinalLessOrEqual (pairing z) (η.bound 1) k

theorem Miller.realSized : RealSized.{u} Miller.formula := by
  intro N z η sat w H k hw power _ cap
  obtain_dep ⟨a, ha, pos⟩ := (formula_iff z η).mp sat
  have eq := z.1.eq_of_same_members a w (fun x => ⟨ha.2 _ hw.1 x, hw.2 _ ha.1 x⟩)
  subst a
  exact size_le z hw pos power cap

theorem Mathias.realSized : RealSized.{u} Mathias.formula := by
  intro N z η sat w H k hw power inf cap
  obtain_dep ⟨a, ha, pos⟩ := (formula_iff z η).mp sat
  have eq := z.1.eq_of_same_members a w (fun x => ⟨ha.2 _ hw.1 x, hw.2 _ ha.1 x⟩)
  subst a
  exact size_le z hw pos power inf cap

/-- At a successor the prefix satisfies CH by proper covering and the
density induction hypothesis. Number the actual next factor there, take
a name for its injection and transport the small basis to the row. -/
theorem successor_basis_for {countable : Bool} (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Definable.Ordered.{u} φ) (small : RealSized.{u} φ)
    (it : Row_iteration_d pairs countable ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    {i B R} (succ : M.SuccessorOf α i) (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (hb : Entry_d M i B F) (hr : Entry_d M i R K) (proper : Proper_d pairs ω B R B)
    (ih : HasBasis_d pairs B R κ) : HasBasis_d pairs D V κ := by
  obtain_dep ⟨id, bij⟩ := ZF.exists_identityBijection zf pairs ω
  have wk := (one.2 ω (hw.isOrdinal kp)).mpr ⟨id, bij.1⟩
  have inf : M.IsInfiniteCardinal pairs ω κ :=
    ⟨ch.1, ZF.exists_inclusionInjection zf pairs (one.1.transitive.memberSubset wk)⟩
  obtain_dep ⟨A, T, t, step, _, raw⟩ := decode_row_for Z hw spec it succ hb hr hd hv
  obtain_dep ⟨nt, na, nu, _, _, _, _, _, force⟩ := (Definable.decode Z φ ρ B R b A T t).mp raw
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  have st := it.1.stages i B R hb hr
  have L := row_repr_order_l zf two st.rows repr (it.1.stages α D V hd hv).order
  obtain_dep ⟨J, equiv, _, ord⟩ := row_repr_map_l zf two st.rows repr
  obtain_dep ⟨E, basis⟩ := ih
  obtain_dep ⟨w, cw, nw, _⟩ := zf_check_l M zf st.base κ
  apply repr_basis Z one.1 equiv ord
  suffices ∃ f, Inj_name_d M B R B b A w f by
    obtain_dep ⟨f, inj⟩ := this
    exact two_basis Z hw inf st.order two L nt inj cw basis
  apply injection_name Z enum onto st.order st.base na nw
  intro U gen gb Q H vq vh
  let N := extension_l M zf B R B U
  have ez := preserves_zfc_l st.order Z gen
  have zn := ZFC.models_zf_l ez
  obtain_dep ⟨e, check, full, inj⟩ := check_map_l st.order zf gen gb
  have nat := image_omega_l (hEN := zn.1) e inj full zf
    (internal_foundation_l st.order zf gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP zn) T (e ω))
  obtain_dep ⟨Y, py⟩ := ZF.exists_powerSet zn (e ω)
  have cap := proper_continuum Z hw power ch inf basis.2.1 basis.2.2 st.order proper
    gen gb ez e check full inj nat py
  have first := proper_omega_one_l st.order Z gen hw proper gb e inj full check one
  have large : N.IsInfiniteCardinal (pairing ez) (e ω) (e κ) :=
    ⟨first.isCardinal zn (pairing ez), ZF.exists_inclusionInjection zn (pairing ez)
      (first.1.transitive.memberSubset ((image_member_l e inj full).mpr wk))⟩
  obtain_dep ⟨u, vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  obtain_dep ⟨T', vt⟩ := name_value_l (R := R) (z := B) (U := U) nt
  let η : Env N 3 := (((Definable.nilEnv Q).push T').push Q).push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ j, Qval_d M B R B U (σ.bound j) (η.bound j) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vt (fun j => Fin.elim0 j)))
  have sat := (forcing_closed_truth_l zf st.order gen φ.code.erase φ.code.closed σ η vals).mp
    ⟨b, gb, force b st.base (gen.proper b gb).2⟩
  have eq := qval_unique_l vh (check κ w cw)
  subst H
  exact small N ez η sat _ _ _ nat py large cap

theorem successor_basis (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Definable.Ordered.{u} φ) (small : RealSized.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    {i B R} (succ : M.SuccessorOf α i) (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (hb : Entry_d M i B F) (hr : Entry_d M i R K) (proper : Proper_d pairs ω B R B)
    (ih : HasBasis_d pairs B R κ) : HasBasis_d pairs D V κ :=
  successor_basis_for Z enum onto hw one power ch spec small it succ hd hv hb hr proper ih

end InfinitaryCombinatorics.CountableSupport

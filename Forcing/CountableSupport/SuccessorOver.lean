import FactorAt
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.TwoStep.FactorExtension
import YesMetaZFC.Model.Forcing.Ground.OrderCongruence

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {B R C S D V α β b A T t : M.Domain} {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "earlier" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U

variable {φ : UnarySchema 2} {ρ : Env M 0} {ω δ F K : M.Domain}

/-- Factor the actual successor quotient over all ground parameters.
The first filter is literally the cut of the row generic. The second
order is the one defined by the stage formula, including its coding. -/
theorem successor_over_for {cs : Bool} (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs cs ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U) :
    ∃ (g : Generic_d M B R B cut) (η : Env (earlier) 3),
      Formula.satisfies η φ.code.erase ∧
      let Q := η.bound 1
      let J := η.bound 2
      ∃ (H : (earlier).Domain → Prop) (j : M.Domain → (earlier).Domain),
        (∀ x s, Check_d M b x s → Qval_d M B R B cut s (j x)) ∧
        (∀ a y, y ∈ j a ↔ ∃ x, M.mem x a ∧ j x = y) ∧ Function.Injective j ∧
        Generic_d (earlier) Q J Q H ∧
        Miso_over_d (later)
          (extension_l (earlier) (preserves_zf_l (it.1.stages α B R hb hr).order zf g) Q J Q H)
          (Gval_d M D V D U) (fun x => Gval_d (earlier) Q J Q H (j x)) := by
  obtain_dep ⟨A, T, t, step, pre, raw⟩ := decode_row_for Z hw spec it succ hb hr hd hv
  obtain_dep ⟨nt, _, nu, _, _, _, _, _, force⟩ := (Definable.decode Z φ ρ B R b A T t).mp raw
  have st := it.1.stages α B R hb hr
  have L := (it.1.stages β D V hd hv).order
  have link := it.1.links α β B R D V hb hr hd hv (fun i hi => (succ i).mpr (Or.inl hi))
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  obtain_dep ⟨P, bij, edge, ord⟩ := row_repr_map_l zf two st.rows repr
  have O := row_repr_order_l zf two st.rows repr L
  have pull := repr_generic Z O L bij ord gen
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have iso := (repr_reg Z L bij ord).dense_ground_l zf O L bij.1.1.1.2 gen hp (by
    intro q hq
    obtain_dep ⟨c, _, cq⟩ := bij.2 q hq.1
    exact ⟨c, q, cq, L.refl q hq.1⟩)
  have data := two_step_factors_over_l st.order zf two O nt pre pull
  dsimp only at data
  rw [first_eq Z st.order link two bij edge gen] at data
  obtain_dep ⟨g, gb, Q, J, J', vq, vj, rel, _, hg, j, chk, full, inj, over⟩ := data
  obtain_dep ⟨u, vu⟩ := name_value_l (R := R) (z := B) (U := cut) nu
  let η : Env (earlier) 3 := (((Definable.nilEnv Q).push J).push Q).push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ i, Qval_d M B R B cut (σ.bound i) (η.bound i) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vj (fun i => Fin.elim0 i)))
  have sat := (forcing_closed_truth_l zf st.order g φ.code.erase φ.code.closed σ η vals).mp
    ⟨b, gb, force b st.base (g.proper b gb).2⟩
  have same (x y : (earlier).Domain) (hx : x ∈ Q) (hy : y ∈ Q) :
      Entry_d (earlier) x y J' ↔ Entry_d (earlier) x y J :=
    ⟨fun h => ((rel x y).mp h).2.2, fun h => (rel x y).mpr ⟨hx, hy, h⟩⟩
  let H := Second_generic_d M zf B R B cut (Pull_generic_d M P U) Q J
  have back := extension_order_congr_l (z := Q) (G := H) (preserves_zf_l st.order zf g) same
  exact_pack ⟨g, η, sat, H, j, chk, full, inj, (generic_order_l same H).mp hg,
    (iso.symm_l.trans_l over).trans_l (back.comp_l j)⟩

theorem successor_over (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (succ : M.SuccessorOf β α) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M β D F) (hv : Entry_d M β V K) (gen : Generic_d M D V D U) :
    ∃ (g : Generic_d M B R B cut) (η : Env (earlier) 3),
      Formula.satisfies η φ.code.erase ∧
      let Q := η.bound 1
      let J := η.bound 2
      ∃ (H : (earlier).Domain → Prop) (j : M.Domain → (earlier).Domain),
        (∀ x s, Check_d M b x s → Qval_d M B R B cut s (j x)) ∧
        (∀ a y, y ∈ j a ↔ ∃ x, M.mem x a ∧ j x = y) ∧ Function.Injective j ∧
        Generic_d (earlier) Q J Q H ∧
        Miso_over_d (later)
          (extension_l (earlier) (preserves_zf_l (it.1.stages α B R hb hr).order zf g) Q J Q H)
          (Gval_d M D V D U) (fun x => Gval_d (earlier) Q J Q H (j x)) :=
  successor_over_for Z hw spec it succ hb hr hd hv gen

end InfinitaryCombinatorics.CountableSupport

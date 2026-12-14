import TwoSeparative

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K b α D V : M.Domain} {ρ : Env M 0} {φ : UnarySchema 2}

variable (M : Structure.{u}) in
set_predicate RowSep_d / rowSep_m (F K α) in M :=
  ⟪∀ D V, entry_sat_l(α, D, F) → entry_sat_l(α, V, K) → separative_sat_l(D, V)⟫

def SepFactor (φ : UnarySchema 2) : Prop :=
  ∀ (N : Structure.{u}), N.Models ZFC → ∀ η : Env N 3, Formula.satisfies η φ.code.erase →
    Separative_d N (η.bound 1) (η.bound 2)

theorem Miller.sepFactor : SepFactor.{u} Miller.formula := by
  intro N z η sat
  obtain_dep ⟨w, hw, pos⟩ := (formula_iff z η).mp sat
  exact separative z hw pos

theorem Mathias.sepFactor : SepFactor.{u} Mathias.formula := by
  intro N z η sat
  obtain_dep ⟨w, hw, pos⟩ := (formula_iff z η).mp sat
  exact separative z hw pos

theorem sep_next (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ) (factor : SepFactor.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    {i} (succ : M.SuccessorOf α i) (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    (ih : RowSep_d M F K i) : Separative_d M D V := by
  obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z it.1 hd succ.predecessor_mem
  obtain_dep ⟨A, T, t, step, _, raw⟩ := decode_row Z hw spec it succ hb hr hd hv
  obtain_dep ⟨nt, _, nu, _, _, _, _, _, force⟩ := (Definable.decode Z φ ρ B R b A T t).mp raw
  obtain_dep ⟨W, C, S, _, two, repr⟩ := step
  have st := it.1.stages i B R hb hr
  have L := row_repr_order_l zf two st.rows repr (it.1.stages α D V hd hv).order
  obtain_dep ⟨J, bij, _, ord⟩ := row_repr_map_l zf two st.rows repr
  apply repr_separative Z bij ord
  apply two_separative Z enum onto st.order two L nt (ih _ _ hb hr)
  intro U gen gb Q H vq vh
  let E := extension_l M zf B R B U
  obtain_dep ⟨u, vu⟩ := name_value_l (R := R) (z := B) (U := U) nu
  let η : Env E 3 := (((Definable.nilEnv Q).push H).push Q).push u
  let σ := (((Definable.nilEnv B).push T).push A).push t
  have vals : ∀ j, Qval_d M B R B U (σ.bound j) (η.bound j) :=
    Fin.cases vu (Fin.cases vq (Fin.cases vh (fun j => Fin.elim0 j)))
  apply factor E (preserves_zfc_l st.order Z gen) η
  exact (forcing_closed_truth_l zf st.order gen φ.code.erase φ.code.closed σ η vals).mp
    ⟨b, gb, force b st.base (gen.proper b gb).2⟩

/-- Projecting common refinements gives the order at every earlier
stage. At a limit the order is exactly comparison of restrictions. -/
theorem sep_limit (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M α D F) (hv : Entry_d M α V K)
    {F' K'} (cut : M.IsRestrictionOf pairs K' K α)
    (lim : Row_limit_d pairs true ω α F' K' α D V)
    (ih : ∀ i, M.mem i α → RowSep_d M F K i) : Separative_d M D V := by
  intro p hp q hq cmp
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 α).mpr ⟨D, hd⟩)
  have L := (sys.stages α D V hd hv).order
  refine (lim.relation p q).mpr ⟨hp, hq, ?_⟩
  intro i R ir x y px qy
  obtain ⟨hi, hr⟩ := (cut.2 i R).mp ir
  obtain_dep ⟨B, hb⟩ := (sys.conditions.2.2 i).mp ((sys.relations.2.2 i).mpr ⟨R, hr⟩)
  have link := sys.links i α B R D V hb hr hd hv (ord.transitive.memberSubset hi)
  have mem {r a} (h : M.mem r D) (rest : M.IsRestrictionOf pairs a r i) : M.mem a B := by
    obtain_dep ⟨z, hz, rz⟩ := link.restrict r h
    exact rz.eq Z.1 rest ▸ hz
  apply ih i hi B R hb hr x (mem hp px) y (mem hq qy)
  intro r hr rx
  obtain_dep ⟨u, hu, up⟩ := splice_below Z link hp px hr rx
  obtain_dep ⟨w, hw, wu, wq⟩ := cmp u hu.1 up
  obtain_dep ⟨z, hz, wz⟩ := link.restrict w hw
  exact ⟨z, hz, link.mono w r z r hw (link.mem r hr) wz (self_restrict Z (link.rows r hr))
    (L.trans w u r hw hu.1 (link.mem r hr) wu hu.2.2), link.mono w q z y hw hq wz qy wq⟩

theorem row_separative (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (spec : Definable.Ordered.{u} φ) (factor : SepFactor.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K)
    (hd : Entry_d M α D F) (hv : Entry_d M α V K) : Separative_d M D V := by
  let η := ((Definable.nilEnv F).push F).push K
  let ψ : UnarySchema 2 := { code := closedₛ rowSep_m (.bound 2) (.bound 1) .newest }
  have read i : ψ.denote η i ↔ RowSep_d M F K i :=
    readₛ rowSep_sat_l M Z.1 (η.push i) (.bound 2) (.bound 1) .newest
  apply (read α).mp ?_ D V hd hv
  apply (it.1.conditions.1.mem ((it.1.conditions.2.2 α).mpr ⟨D, hd⟩)).induction (ψ.denote η)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d zf ψ.neg η α
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC i⟩
  intro i _ ih
  apply (read i).mpr
  intro B R hb hr
  obtain_dep ⟨F', K', _, cut, _, action⟩ := row_iteration_step_l zf hw
    (order_rule Z hw (Definable.ordered_factor Z φ spec ρ)) it hb hr
  rcases action with ⟨⟨j, succ⟩, _⟩ | lim
  · exact sep_next Z enum onto hw spec factor it succ hb hr ((read j).mp (ih j succ.predecessor_mem))
  · exact sep_limit Z it.1 hb hr cut lim (fun j hj => (read j).mp (ih j hj))

end InfinitaryCombinatorics.CountableSupport

import MathiasMadPrefix
import MathiasMadForced

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

private theorem prefix_at_sat_l (hE : Extensional M) {m}
    (φ : {body : Formula 1 2 // body.FreeClosed}) (η : Env M m) (e : Fin 2 → Term m)
    (B R z p : Term m) :
    Formula.satisfies η (force_at_m φ.val e B R z p) ↔
      Forces_d M (B.eval η) (R.eval η) (z.eval η) φ.val
        ⟨fun i => (e i).eval η, fun _ => B.eval η⟩ (p.eval η) :=
  force_at_anchor_sat_l hE φ.val φ.property η e B R z p B

variable (M : Structure.{u}) in
set_predicate MathiasBreaksPrefix_d / mathiasBreaksPrefix_m () bound in M :=
  ⟪∀ ω b δ F K α γ B R D V w a, Formula.satisfies_isOmega_iff(ω) →
    mathiasHistory_sat_l(ω, b, δ, F, K) → α ∈ γ →
    entry_sat_l(α, B, F) → entry_sat_l(α, R, K) → entry_sat_l(γ, D, F) → entry_sat_l(γ, V, K) →
    check_sat_l(b, ω, w) → name_sat_l(B, a) → ∀ p ∈ B,
    prefix_at_sat_l[⟨madFamily_m (.bound 1) .newest, madFamily_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], B, R, B, p) →
    prefix_at_sat_l[⟨losesMad_m (.bound 1) .newest, losesMad_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[a,w], D, V, D, p)⟫

noncomputable def mathiasBreaksPrefix : Sentence :=
  ⟨mathiasBreaksPrefix_m, mathiasBreaksPrefix_m_freeClosed⟩

/-- At each strictly later row, the *same* condition forces that the
*same* name admits an infinite real almost disjoint from every member.
Neither the stage index nor the name is required to be standard. -/
theorem derives_mathiasBreaksPrefix : Derives ZFC mathiasBreaksPrefix := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (mathiasBreaksPrefix_sat_l G z.1 η).mpr
  intro ω b δ F K α γ B R D V w a hw history ha hb hr hd hv cw na p hp force
  have it := read_mathias_history z history
  have st := it.1.stages α B R hb hr
  have row := it.1.stages γ D V hd hv
  have hzf := ZFC.models_zf_l z
  have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have link := it.1.links α γ B R D V hb hr hd hv (ord.transitive.memberSubset ha)
  have pd := link.mem p hp
  have nd : p ≠ D := fun e => KP.mem_irrefl_d (ZF.modelsKP hzf) D (e ▸ pd)
  have nw := check_name_l G (check_range_l G hzf) st.base cw
  apply forces_countable_l row.order hzf enum onto (losesMad_m (.bound 1) .newest)
    (losesMad_m_freeClosed _ _ rfl rfl) _ (Fin.cases (row_name_l link na)
      (Fin.cases (row_name_l link nw) (fun i => Fin.elim0 i))) pd nd
  intro U gen gp ξ val
  obtain_dep ⟨j, h⟩ := prefix_model z st.order row.order link gen
  have gb := h.generic.upward p b ⟨hp, gp⟩ st.base (st.top p hp)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l st.order hzf h.generic gb
  have nat := image_omega_l (hEN := h.zfc.1) e inj full hzf
    (internal_foundation_l st.order hzf h.generic) hw
    (fun C => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l h.zfc)) C (e ω))
  obtain_dep ⟨A, va⟩ := name_value_l (R := R) (z := B) (U := fun x => G.mem x B ∧ U x) na
  let N := extension_l G hzf B R B (fun x => G.mem x B ∧ U x)
  let ζ : Env N 2 := ((Definable.nilEnv (M := N) (e ω)).push (e ω)).push A
  have old := (forcing_closed_truth_l hzf st.order h.generic (madFamily_m (.bound 1) .newest)
    (madFamily_m_freeClosed _ _ rfl rfl)
    (⟨Surface.sp_cons a (Surface.sp_cons w Fin.elim0), fun _ => B⟩ : Env G 2) ζ
    (Fin.cases va (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i)))).mp ⟨p, ⟨hp, gp⟩, force⟩
  have fam : MadFamily_d (pairing h.zfc) (e ω) A :=
    (madFamily_sat_l (pairing h.zfc) h.zfc.1 ζ (.bound 1) .newest).mp old
  have ew : ξ.bound 1 = j (e ω) := qval_unique_l (val 1) (h.names _ _ (chk ω w cw))
  have ea : ξ.bound 0 = j A := qval_unique_l (val 0) (h.names _ _ va)
  apply (losesMad_sat_l _ ξ (.bound 1) .newest).mpr
  change LosesMad_d _ (ξ.bound 1) (ξ.bound 0)
  rw [ew, ea]
  exact Mathias.destroys_prefix_mad z hw it ha hb hr hd hv gen h nat fam

end Values

end InfinitaryCombinatorics.CountableSupport

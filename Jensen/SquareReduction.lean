import SquareTail

/-! # The global-to-local implication in the membership language

The hypothesis only concerns limit rows in the open interval (κ, θ).
We allow the input to be a relation, so multiple choices away from
prescribed initial segments do not require a global well-order of L. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ G : M.Domain}

theoremₛ truncate (h : M.Models ZFC) (hw : M.IsOmega ω)
    (wk : M.MemberSubset ω κ) (ho : M.IsOrdinal θ)
    (p : Preliminary_d (pairs (ZFC.models_zf_l h)) ω κ θ G) :
    ∃ H, Regressive (ZFC.models_zf_l h) κ θ H := by
  let Z := ZFC.models_zf_l h
  let I := pairs Z
  obtainₛ T, high := ⟪b ∈ θ | Formula.satisfies_isLimitOrdinal_iff(b) ∧ κ ∈ b⟫
  obtainₛ P, pow := ⟪𝒫(θ)⟫
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push κ |>.push G
  let φ : BinarySchema 3 := {code := closedₛ trim_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have read b C : φ.denote ρ b C ↔ Trim_d ω κ G b C := readₛ trim_sat_l Z.1 ..
  obtain ⟨H,fn,sel⟩ := ZFC.uniformize_formula_l I h φ ρ (X := T) (Y := P) (by
    intro b hb
    obtain ⟨bt,bl,kb⟩ := (high b).mp hb
    obtain ⟨C,bc⟩ := trim_exists Z hw p bt bl kb
    have cl := (trim_row Z hw wk p bt bl kb bc).1
    exact ⟨C,(pow C).mpr fun x hx => ho.transitive b bt x (cl.1 x hx),(read b C).mpr bc⟩)
  refine ⟨H,fn.1,fun b bt bl kb => (fn.2.1 b).mp ((high b).mpr ⟨bt,bl,kb⟩),?_⟩
  intro b bt bl kb C bc
  obtain ⟨cl,⟨δ,db,sh⟩,coh⟩ := trim_row Z hw wk p bt bl kb ((read b C).mp (sel b C bc))
  obtain ⟨τ,r,le,rank⟩ := (short_iff_rank Z (bl.1.mem db) bl.1 cl.1).mp sh
  have tb : M.mem τ b := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) rank.1 (bl.1.mem db) with e|l|l
    · exact e.symm ▸ db
    · exact bl.1.transitive δ db τ l
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (le δ l)).elim
  exact ⟨cl,⟨τ,r,tb,rank⟩,fun a ha => ⟨(coh a ha).1,fun A aa =>
    (coh a ha).2 A ((read a A).mp (sel a A aa))⟩⟩

theoremₛ of_preliminary (h : M.Models ZFC) (hw : M.IsOmega ω)
    (ko : M.IsOrdinal κ) (wk : M.MemberSubset ω κ) (ho : M.IsOrdinal θ)
    (p : Preliminary_d (pairs (ZFC.models_zf_l h)) ω κ θ G) :
    Holds κ θ := by
  obtain ⟨H,data⟩ := truncate h hw wk ho p
  exact compress (ZFC.models_zf_l h) ko ho data

variable (Z : M.Models ZF) in
set_predicate ReductionLaw_d / reductionLaw_m () in M using (pairs Z), Z :=
  ⟪∀ ω κ θ G, Formula.satisfies_isOmega_iff(ω) → Formula.satisfies_isOrdinal_iff(κ) →
    ω ⊆ κ → Formula.satisfies_isOrdinal_iff(θ) →
    preliminary_sat_l(ω,κ,θ,G) → square_sat(κ,θ)⟫

def reductionLaw : Sentence := ⟨reductionLaw_m,reductionLaw_m_freeClosed⟩

theoremₛ reduction_models (h : M.Models ZFC) : M.SatisfiesSentence reductionLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  let Z := ZFC.models_zf_l h
  apply (reductionLaw_sat_l Z Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  exact fun _ _ _ _ hw ko wk ho p => of_preliminary h hw ko wk ho p

theoremₛ reduction_derives : Derives ZFC reductionLaw :=
  of_models (.zf .extensionality) fun _ => reduction_models

theoremₛ reduction_in_L_derives : Derives ZF (inL reductionLaw) := by
  apply in_L
  intro N h
  have Z : N.Models ZF := ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩
  exact reduction_models (js_zfc_l Z (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.Square

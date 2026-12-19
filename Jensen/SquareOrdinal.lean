import SquareConstructible

/-! # Using an ordinal as the bound

The compression argument only needs an ordinal above or equal to ω.
For a smaller bound there are no nonzero limit indices below its
Hartogs number, even when the model has nonstandard natural numbers. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable {ω κ θ δ S F : M.Domain}

theoremₛ below_omega (Z : M.Models ZF) (hw : M.IsOmega ω)
    (kw : M.mem κ ω) (ht : M.IsHartogsNumber (pairs Z) θ κ) : Holds κ θ := by
  let K := ZF.modelsKP Z
  have wo := hw.isOrdinal K
  have wt : ¬ M.mem ω θ := by
    intro h
    exact (ZF.omega_cardinal_l (pairs Z) Z hw).2 κ kw
      (ZF.equinumerous_of_cardinalLessOrEqual Z (pairs Z) (ZF.exists_inclusionInjection Z (pairs Z)
        (wo.transitive _ kw)) ((ht.2 _ wo).mp h))
  obtain ⟨S,l⟩ := limits Z θ ht.1
  have none (b) (m : M.mem b S) : False := by
    have bt := ((l b).mp m).1
    have bl := (limit_iff ht.1 bt).mp ((l b).mp m)
    rcases KP.ordinal_trichotomy_l K wo bl.1 with e|h|h
    · exact wt (e.symm ▸ bt)
    · exact wt (ht.1.transitive b bt _ h)
    exact KP.mem_irrefl_d K b (hw.subset_limitOrdinal K bl b h)
  obtain ⟨e,empty,_⟩ := hw.1.1
  obtainₛ P, pow := ⟪𝒫(θ)⟫
  have no {x y} : ¬ Rd_entry_d x y e := fun ⟨z,_,m⟩ => empty z m
  exact ⟨S,l,e,P,pow,⟨fun z h => (empty z h).elim,fun b h => (none b h).elim,
    fun _ _ _ _ _ _ h _ => (no h).elim⟩,fun _ _ h => (no h).elim⟩

theoremₛ lZF (h : M.Models ZFL) : M.Models ZF :=
  ⟨h.1,fun _ hs => h.2 _ (.zf hs)⟩

theoremₛ at_ordinal (h : M.Models ZFL) (ko : M.IsOrdinal κ)
    (ht : M.IsHartogsNumber (pairs (lZF h)) θ κ) : Holds κ θ := by
  let Z := lZF h
  obtainₛ w, hw := ⟪ωₛ[M]⟫
  by_cases a : M.mem κ w
  · exact below_omega Z hw a ht
  have wk : M.MemberSubset w κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hw.isOrdinal (ZF.modelsKP Z)) ko with e|m|m
    · subst w; exact fun _ v => v
    · exact ko.transitive _ m
    exact (a m).elim
  have vl := h.2 _ .constructible
  let f := fun _ : FreeVarId => Classical.choice M.nonempty
  have all := (vl_sat_l (ZF.modelsKP Z) f).mp
    ((Structure.satisfiesSentence_iff M Axioms.vl_axiom).mp vl f)
  exact (Fine.cofinal_levels Z hw all).square (js_zfc_l Z vl) hw ko wk ht

variable (Z : M.Models ZF) in
set_predicate OrdinalLaw_d / ordinalLaw_m () in M using (pairs Z), Z, Z.1 :=
  ⟪∀ κ θ, Formula.satisfies_isOrdinal_iff(κ) → hartogs_sat_l(θ,κ) → square_sat(κ,θ)⟫

def ordinalStatement : Sentence := ⟨ordinalLaw_m,ordinalLaw_m_freeClosed⟩

theoremₛ ordinal_iff (Z : M.Models ZF) :
    M.SatisfiesSentence ordinalStatement ↔
      ∀ κ θ, M.IsOrdinal κ → M.IsHartogsNumber (pairs Z) θ κ → Holds κ θ := by
  rw [Structure.satisfiesSentence_iff]
  have step f := ordinalLaw_sat_l Z (⟨Fin.elim0,f⟩ : Env M 0)
  exact ⟨fun h => (step fun _ => Classical.choice M.nonempty).mp (h _),fun h f => (step f).mpr h⟩

theoremₛ ordinal_models (h : M.Models ZFL) : M.SatisfiesSentence ordinalStatement :=
  (ordinal_iff (lZF h)).mpr fun _ _ => at_ordinal h

theoremₛ ordinal_derives : Derives ZFL ordinalStatement :=
  of_models (.zf .extensionality) fun _ => ordinal_models

theoremₛ ordinal_in_L_derives : Derives ZF (inL ordinalStatement) :=
  in_L _ fun _ => ordinal_models

end InfinitaryCombinatorics.Jensen.Square

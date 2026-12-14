import SuccessorBasis

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate RowBasis_d / rowBasis_m (F K κ i) in M using I :=
  ⟪∀ B R, entry_sat_l(i, B, F) → entry_sat_l(i, R, K) → hasBasis_sat_l(B, R, κ)⟫

variable {ω κ P γ δ F K b : M.Domain} {ρ : Env M 0} {φ : UnarySchema 2}

/-- Internal transfinite induction. In particular, the limit step does
not require the model's cofinal sequence to be externally well founded. -/
theorem countable_density (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (spec : Definable.IsProper.{u} φ) (small : RealSized.{u} φ) (sep : SepFactor.{u} φ)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema φ)) ρ δ F K) :
    PrefixDensity pairs γ F K κ := by
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z φ spec ρ)
  have proper := row_iteration_proper_l Z hw rule pr it
  have inf := (successor_facts Z hw one two).2.2.1
  let η := (((Definable.nilEnv F).push F).push K).push κ
  let ψ : UnarySchema 3 := { code := closedₛ rowBasis_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i : ψ.denote η i ↔ RowBasis_d pairs F K κ i :=
    readₛ rowBasis_sat_l pairs Z.1 (η.push i) (.bound 3) (.bound 2) (.bound 1) .newest
  intro α D V ha hd hv
  apply (read α).mp ?_ D V hd hv
  apply (two.1.mem ha).inductionWithin (ψ.denote η)
  · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d zf ψ.neg η α
    exact ⟨C, fun i => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC i⟩
  intro i ord le ih
  have hi := le.elim (fun eq => eq.symm ▸ ha) (fun ia => two.1.transitive α ha i ia)
  apply (read i).mpr
  intro B R hb hr
  obtain_dep ⟨F', K', _, cut, _, action⟩ := row_iteration_step_l zf hw rule it hb hr
  rcases action with ⟨⟨j, succ⟩, _⟩ | lim
  · obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z it.1 hb succ.predecessor_mem
    exact successor_basis Z enum onto hw one power ch spec.toOrdered small it succ hb hr hc hs
      (proper j C S hc hs) ((read j).mp (ih j succ.predecessor_mem) C S hc hs)
  · apply limit_basis Z hw power ch inf ((two.2 i ord).mp hi) it.1 hb hr cut lim _ _
      (proper i B R hb hr) it.2.1
    · intro j _ U T hu ht
      exact row_separative Z enum onto hw spec.toOrdered sep it hu ht
    · intro j U T hj hu ht
      exact (read j).mp (ih j hj) U T hu ht

end InfinitaryCombinatorics.CountableSupport

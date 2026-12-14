import LongModels
import YesMetaZFC.Model.SetTheory.ProjectSoundness

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values

variable (M : Structure.{u}) in
set_predicate Eventually_d / eventually_m (w f g) in M :=
  ⟪∃ n ∈ w, ∀ i ∈ w, n ∈ i → ∀ x y, entry_sat_l(i, x, f) → entry_sat_l(i, y, g) →
    (Formula.satisfies_extensionalEq_iff_eq(x, y) ∨ x ∈ y)⟫

variable (M : Structure.{u}) in
set_predicate SplitFamily_d / splitFamily_m (w X) in M :=
  ⟪(∀ x ∈ X, x ⊆ w) ∧ ∀ y, y ⊆ w → (∀ n ∈ w, ∃ m ∈ y, n ∈ m) →
    ∃ x ∈ X, split_sat_l(w, y, x)⟫

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate DomFamily_d / domFamily_m (w X) in M using I :=
  ⟪(∀ g ∈ X, Formula.satisfies_isFunctionFromTo_iff(g, w, w)) ∧
    ∀ f, Formula.satisfies_isFunctionFromTo_iff(f, w, w) → ∃ g ∈ X, eventually_sat_l(w, f, g)⟫

set_predicate UnbFamily_d / unbFamily_m (w X) in M using I :=
  ⟪(∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f, w, w)) ∧
    ∀ g, Formula.satisfies_isFunctionFromTo_iff(g, w, w) → ∃ f ∈ X, ¬ eventually_sat_l(w, f, g)⟫

set_predicate DomLeast_d / domLeast_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X, g) ∧ domFamily_sat_l(w, X)) ∧
    ∀ μ ∈ g, ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X, μ) → ¬ domFamily_sat_l(w, X)⟫

set_predicate UnbLeast_d / unbLeast_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X, g) ∧ unbFamily_sat_l(w, X)) ∧
    ∀ μ ∈ g, ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X, μ) → ¬ unbFamily_sat_l(w, X)⟫

set_predicate SplitLeast_d / splitLeast_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X, g) ∧ splitFamily_sat_l(w, X)) ∧
    ∀ μ ∈ g, ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X, μ) → ¬ splitFamily_sat_l(w, X)⟫

set_predicate BaseValues_d / baseValues_m (w k g Q) in M using I :=
  ⟪Formula.satisfies_isOmega_iff(w) ∧ hartogs_sat_l(k, w) ∧ hartogs_sat_l(g, k) ∧
    Formula.satisfies_isPowerSet_iff(Q, w) ∧ Formula.satisfies_isCardinalOf_iff(g, Q)⟫

set_predicate DC_d / dc_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧ domLeast_sat_l(w, g)⟫

set_predicate BSDC_d / bsdc_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧
    unbLeast_sat_l(w, g) ∧ splitLeast_sat_l(w, g) ∧ domLeast_sat_l(w, g)⟫

end

noncomputable def dc : Sentence := ⟨dc_m, dc_m_freeClosed⟩
noncomputable def bsdc : Sentence := ⟨bsdc_m, bsdc_m_freeClosed⟩

def withSentence (a : Sentence) : SetTheory.Theory := fun s => ZFC s ∨ s = a

/-- Exact reading of the three minimum-cardinality predicates. -/
theorem read_least (I : kpair_convention_l.Interpretation M) (w g : M.Domain) :
    (DomLeast_d I w g ↔ LeastSize I g (DominatingFamily I w)) ∧
    (UnbLeast_d I w g ↔ LeastSize I g (UnboundedFamily I w)) ∧
    (SplitLeast_d I w g ↔ LeastSize I g (SplittingFamily M w)) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Separate generic extensions of the same CH ground. Each object
sentence is evaluated in the membership structure of its own quotient. -/
theorem models :
    (∃ N : Structure.{1}, N.Models (withSentence dc)) ∧
    (∃ N : Structure.{1}, N.Models (withSentence bsdc)) := by
  obtain_dep ⟨G, z, count, w, k, g, P, data⟩ := ch_ground
  obtain_dep ⟨e, onto⟩ := count
  constructor
  · obtain_dep ⟨_, _, _, _, D, V, U, _, _, _, _, _, nz, a, b, c, Q, ha, hb, hc, power, card, dom⟩ :=
      Miller.extension_model z e onto data
    let N := extension_l G (ZFC.models_zf_l z) D V D U
    refine ⟨N, nz.1, fun s hs => ?_⟩
    rcases hs with h | rfl
    · exact nz.2 s h
    rw [Structure.satisfiesSentence_iff]
    intro f
    exact (dc_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
      ⟨a, b, c, Q, ⟨ha, hb, hc, power, card⟩, (read_least (pairing nz) a c).1.mpr dom⟩
  · obtain_dep ⟨_, _, _, _, D, V, U, _, _, _, _, _, nz, a, b, c, Q, ha, hb, hc, power, card,
        ub, split, dom⟩ := Mathias.extension_model z e onto data
    let N := extension_l G (ZFC.models_zf_l z) D V D U
    refine ⟨N, nz.1, fun s hs => ?_⟩
    rcases hs with h | rfl
    · exact nz.2 s h
    rw [Structure.satisfiesSentence_iff]
    intro f
    obtain ⟨rd, rb, rs⟩ := read_least (pairing nz) a c
    exact (bsdc_sat_l (pairing nz) nz.1 (⟨Fin.elim0, f⟩ : Env N 0)).mpr
      ⟨a, b, c, Q, ⟨ha, hb, hc, power, card⟩, rb.mpr ub, rs.mpr split, rd.mpr dom⟩

/-- Syntactic consistency for the two augmented theories in the upstream
Project proof system. The sentences specify the values in the final models. -/
theorem consistency : Consistent (withSentence dc) ∧ Consistent (withSentence bsdc) := by
  obtain ⟨⟨_, h⟩, ⟨_, k⟩⟩ := models
  exact ⟨FirstOrderSemantics.consistent_l h, FirstOrderSemantics.consistent_l k⟩

/-- Both conjunctions require a continuum strictly above the first
uncountable cardinal. This is the common obstruction in a CH model. -/
theorem excludes_ch {w k g Q} (base : BaseValues_d pairs w k g Q) : ¬ CH_d pairs := by
  obtain ⟨hw, one, two, power, _, eq⟩ := base
  obtain_dep ⟨f, hf⟩ := eq
  have h : M.IsHartogsNumber pairs g k := two
  exact ZF.not_ch_l pairs zf hw power one ⟨f, hf.1⟩ (h.not_cardinalLessOrEqual kp)

def IndependentValue (s : Sentence) : Prop :=
  ¬ Derives ZFC s ∧ ¬ Derives ZFC (⟨.neg s.1, s.2⟩ : Sentence)

private theorem independence_of_models (s : Sentence)
    (yes : ∃ N : Structure.{1}, N.Models (withSentence s))
    (no : ∀ (N : Structure.{1}) (z : N.Models ZFC), CH_d (pairing z) → ¬ N.SatisfiesSentence s) :
    IndependentValue s := by
  constructor
  · intro proof
    obtain_dep ⟨N, h⟩ := ch_model_l
    have z : N.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl ht)⟩
    obtain ⟨a⟩ := N.nonempty
    have hc := h.2 _ (Or.inr rfl)
    rw [Structure.satisfiesSentence_iff] at hc
    exact no N z ((ch_sat_l (pairing z) z.1 (Definable.nilEnv a)).mp (hc (fun _ => a)))
      (FirstOrderSemantics.sound_l z proof)
  · intro proof
    obtain_dep ⟨N, h⟩ := yes
    have z : N.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl ht)⟩
    obtain ⟨a⟩ := N.nonempty
    have neg := FirstOrderSemantics.sound_l z proof
    have pos := h.2 s (Or.inr rfl)
    rw [Structure.satisfiesSentence_iff] at pos neg
    exact (Formula.satisfies_neg_iff (Definable.nilEnv a) _).mp
      (neg (fun _ => a)) (pos (fun _ => a))

/-- Independence of the complete value sentences. Both include the
conjunct that the continuum has size aleph two. -/
theorem independence : IndependentValue dc ∧ IndependentValue bsdc := by
  constructor
  · apply independence_of_models dc models.1
    intro N z ch sat
    obtain ⟨a⟩ := N.nonempty
    rw [Structure.satisfiesSentence_iff] at sat
    obtain_dep ⟨_, _, _, _, base, _⟩ :=
      (dc_sat_l (pairing z) z.1 (Definable.nilEnv a)).mp (sat (fun _ => a))
    exact excludes_ch z base ch
  · apply independence_of_models bsdc models.2
    intro N z ch sat
    obtain ⟨a⟩ := N.nonempty
    rw [Structure.satisfiesSentence_iff] at sat
    obtain_dep ⟨_, _, _, _, base, _⟩ :=
      (bsdc_sat_l (pairing z) z.1 (Definable.nilEnv a)).mp (sat (fun _ => a))
    exact excludes_ch z base ch

end Values

end InfinitaryCombinatorics.CountableSupport

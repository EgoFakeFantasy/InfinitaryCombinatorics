import MadUpper
import SmallSentences

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate LosesMad_d / losesMad_m (w A) in M :=
  ⟪∃ X, infiniteReal_sat_l(w, X) ∧ ∀ a ∈ A, ¬ meetsInf_sat_l(w, X, a)⟫

namespace Values
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate MadLeast_d / madLeast_m (w g) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(g) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A, g) ∧ madFamily_sat_l(w, A)) ∧
    ∀ μ ∈ g, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A, μ) → ¬ madFamily_sat_l(w, A)⟫

set_predicate MathiasMad_d / mathiasMad_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w, k, g, Q) ∧ unbLeast_sat_l(w, g) ∧
    splitLeast_sat_l(w, g) ∧ domLeast_sat_l(w, g) ∧ reapLeast_sat_l(w, g) ∧ madLeast_sat_l(w, g)⟫

set_predicate MadSandwich_d / madSandwich_m () bound in M using I :=
  ⟪∀ w, Formula.satisfies_isOmega_iff(w) →
    (∀ μ A, Formula.satisfies_isOrdinal_iff(μ) → Formula.satisfies_cardinalLessOrEqual_iff(A, μ) →
      madFamily_sat_l(w, A) → ∃ B, Formula.satisfies_cardinalLessOrEqual_iff(B, μ) ∧
        unbFamily_sat_l(w, B)) ∧
    ∀ Q, Formula.satisfies_isPowerSet_iff(Q, w) → ∃ A, A ⊆ Q ∧ madFamily_sat_l(w, A)⟫

end

noncomputable def mathiasMad : Sentence := ⟨mathiasMad_m, mathiasMad_m_freeClosed⟩
noncomputable def madSandwich : Sentence := ⟨madSandwich_m, madSandwich_m_freeClosed⟩

theorem read_mad_least (I : kpair_convention_l.Interpretation M) (w g : M.Domain) :
    MadLeast_d I w g ↔ LeastSize I g (MadFamily_d I w) := Iff.rfl

/-- Witness form of 𝔟 ≤ 𝔞 ≤ 𝔠 in the Project proof calculus. All
families, sizes, function graphs and injections are internal. -/
theorem derives_madSandwich : Derives ZFC madSandwich := by
  apply FirstOrderSemantics.complete_l extensionality
  intro G z
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (madSandwich_sat_l (pairing z) z.1 (⟨Fin.elim0, f⟩ : Env G 0)).mpr
  intro w hw
  exact ⟨fun _ _ ord size mad => Mad.unbounded_of_mad z hw ord size mad,
    fun _ py => Mad.exists_mad z hw py⟩

theorem mad_least_of_unbounded {w Q g} (hw : M.IsOmega w) (py : M.IsPowerSetOf Q w)
    (size : M.IsCardinalOf pairs g Q) (ub : LeastSize pairs g (UnboundedFamily pairs w)) :
    LeastSize pairs g (MadFamily_d pairs w) := by
  obtain_dep ⟨A, sub, mad⟩ := Mad.exists_mad Z hw py
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨v, hv⟩ := size.2.symm zf pairs
  refine ⟨size.1, ⟨A, ZF.exists_compositionInjection zf pairs hf hv.1, mad⟩, ?_⟩
  intro μ lt B small hb
  obtain_dep ⟨X, tiny, unb⟩ := Mad.unbounded_of_mad Z hw (size.1.1.mem lt) small hb
  exact ub.2.2 μ lt X tiny unb

/-- A checked old MAD has an internal witness to destruction, not just a
size calculation. The witness depends on the old family. -/
theorem old_mad_loses {N : Structure.{u}} (nz : N.Models ZFC)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {w κ γ P} (ground : GroundCH_d pairs w κ γ P)
    (large : LeastSize (pairing nz) (e γ) (MadFamily_d (pairing nz) (e w)))
    {A} (mad : MadFamily_d pairs w A) : LosesMad_d N (e w) (e A) := by
  obtain ⟨hw, one, two, power, ch⟩ := ground
  obtain ⟨_, kg, _⟩ := successor_facts Z hw one two
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  have sub : M.MemberSubset A P := fun a ha => (power a).mpr (mad.2.1 a ha).1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨k, hk⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  have small : N.CardinalLessOrEqual (pairing nz) (e A) (e κ) :=
    ⟨e k, image_injection_l e inj full hk⟩
  apply Classical.byContradiction
  intro no
  apply large.2.2 (e κ) (mem.mpr kg) (e A) small
  obtain_dep ⟨j, hj⟩ := mad.1
  refine ⟨⟨e j, image_injection_l e inj full hj⟩, ?_, ?_, ?_⟩
  · intro a ha
    obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
    obtain ⟨xw, many⟩ := mad.2.1 x hx
    constructor
    · intro i hi
      obtain_dep ⟨n, hn, rfl⟩ := (full x i).mp hi
      exact mem.mpr (xw n hn)
    intro i hi
    obtain_dep ⟨n, hn, rfl⟩ := (full w i).mp hi
    obtain_dep ⟨t, tx, nt⟩ := many n hn
    exact ⟨e t, mem.mpr tx, mem.mpr nt⟩
  · intro a ha b hb overlap
    obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
    obtain_dep ⟨y, hy, rfl⟩ := (full A b).mp hb
    apply congrArg e
    apply mad.2.2.1 x hx y hy
    intro n hn
    obtain_dep ⟨i, ix, iy, ni⟩ := overlap (e n) (mem.mpr hn)
    obtain_dep ⟨t, tx, rfl⟩ := (full x i).mp ix
    exact ⟨t, tx, mem.mp iy, mem.mp ni⟩
  intro X big
  apply Classical.byContradiction
  intro none
  exact no ⟨X, big, fun a ha hit => none ⟨a, ha, hit⟩⟩

/-- One quotient and one checked ground embedding: simultaneously the
five minima, the continuum, and escape from every ground MAD. -/
theorem mathias_mad_generic {ω κ γ P b δ F K D V} {ρ : Env M 0}
    (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Mathias.formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) :
    let N := extension_l M zf D V D U
    (∀ η : Env N 0, Formula.satisfies η mathiasMad_m) ∧
      ∃ e : M.Domain → N.Domain, (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
        ∀ A, MadFamily_d pairs ω A → LosesMad_d N (e ω) (e A) := by
  obtain ⟨hw, one, two, power, ch⟩ := ground
  obtain_dep ⟨nz, e, chk, full, inj, nat, first, second, _, ub, split, dom, reap, Q, py, size⟩ :=
    Mathias.omega_two_reaping Z hw one two power ch it hd hv gen
  have large := mad_least_of_unbounded nz nat py size ub
  refine ⟨fun η => (mathiasMad_sat_l (pairing nz) nz.1 η).mpr ?_,
    e, chk, fun A mad => old_mad_loses Z nz e inj full (κ := κ) (P := P)
      ⟨hw, one, two, power, ch⟩ large mad⟩
  exact ⟨e ω, e κ, e γ, Q, ⟨nat, first, second, py, size⟩, ub, split, dom, reap, large⟩

/-- Keep the very same model, the same ω and both Hartogs ordinals of
the long Mathias construction, adding exactly the MAD minimum. -/
theorem mathias_mad_model : ∃ N : Structure.{1}, N.Models (withSentence mathiasMad) := by
  obtain ⟨N, h⟩ := mathias_reaping_model
  have z : N.Models ZFC := ⟨h.1, fun t ht => h.2 t (Or.inl ht)⟩
  have old := h.2 bsdrc (Or.inr rfl)
  rw [Structure.satisfiesSentence_iff] at old
  refine ⟨N, z.1, fun s hs => ?_⟩
  rcases hs with prev | rfl
  · exact z.2 s prev
  rw [Structure.satisfiesSentence_iff]
  intro f
  let η : Env N 0 := ⟨Fin.elim0, f⟩
  obtain_dep ⟨w, k, g, Q, base, ub, split, dom, reap⟩ :=
    (bsdrc_sat_l (pairing z) z.1 η).mp (old f)
  exact (mathiasMad_sat_l (pairing z) z.1 η).mpr
    ⟨w, k, g, Q, base, ub, split, dom, reap, mad_least_of_unbounded z base.1
      base.2.2.2.1 base.2.2.2.2 ub⟩

theorem mathias_mad_consistency : Consistent (withSentence mathiasMad) := by
  obtain ⟨_, h⟩ := mathias_mad_model
  exact FirstOrderSemantics.consistent_l h

end Values

end InfinitaryCombinatorics.CountableSupport

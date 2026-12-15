import MathiasMad

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad

/- A row is positive for the generated ideal exactly when every tail has
a point outside the union of each internally finite subfamily. Use an
injection into a member of the model's ω, not external finiteness. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate PositiveRows_d / positiveRows_m (w A R) in M using I :=
  ⟪∀ j ∈ w, ∀ i ∈ w, ∀ k ∈ w, ∀ L, L ⊆ A →
    Formula.satisfies_cardinalLessOrEqual_iff(L, k) →
    ∃ m ∈ w, i ∈ m ∧ entry_sat_l(j, m, R) ∧ ∀ a ∈ L, ¬ m ∈ a⟫

variable (M : Structure.{u}) in
set_predicate HitsRows_d / hitsRows_m (w R a) in M :=
  ⟪∀ j ∈ w, ∀ i ∈ w, ∃ m ∈ w, i ∈ m ∧ m ∈ a ∧ entry_sat_l(j, m, R)⟫

/- The witness is one member of A, not just one element of the ideal.
We use the name OneHit for this particular convention. -/
variable (I : kpair_convention_l.Interpretation M) in
set_predicate OneHit_d / oneHit_m (w A) in M using I :=
  ⟪∀ R, positiveRows_sat_l(w, A, R) → ∃ a ∈ A, hitsRows_sat_l(w, R, a)⟫

variable (M : Structure.{u}) in
set_predicate FiniteCut_d / finiteCut_m (X L e i t) in M :=
  ⟪∀ a ∈ L, entry_sat_l(a, i, e) → ∀ m ∈ X, m ∈ a → ¬ t ∈ m⟫

variable {w A X L k : M.Domain}

/-- Common cutoff for the overlaps with an internally finite family.
This argument applies without ω-standardness, both in the ground and
in the generic extension. -/
theorem finite_cut (hw : M.IsOmega w) (sub : M.MemberSubset X w)
    (hk : M.mem k w) (size : M.CardinalLessOrEqual pairs L k)
    (orth : ∀ a, M.mem a L → ¬ MeetsInf_d M w X a) :
    ∃ t, M.mem t w ∧ ∀ m, M.mem m X → M.mem t m → ∀ a, M.mem a L → ¬ M.mem m a := by
  obtain_dep ⟨e, inj⟩ := size
  let η := (((Definable.nilEnv w).push X).push L).push e
  let φ : BinarySchema 3 := {
    code := closedₛ finiteCut_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have law i t : φ.denote η i t ↔ FiniteCut_d M X L e i t :=
    readₛ finiteCut_sat_l M Z.1 ((η.push i).push t) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, hit⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := w) (by
    intro i hi
    by_cases all : ∃ a, M.mem a L ∧ Entry_d M a i e
    · obtain_dep ⟨a, ha, ai⟩ := all
      obtain_dep ⟨t, no⟩ := Classical.not_forall.mp (orth a ha)
      obtain_dep ⟨ht, cut⟩ := Classical.not_imp.mp no
      refine ⟨t, ht, (law i t).mpr (fun b _ bi m mx mb tm => ?_)⟩
      exact cut ⟨m, mx, inj.2 b a i bi ai ▸ mb, tm⟩
    exact ⟨i, hi, (law i i).mpr (fun a ha ai => (all ⟨a, ha, ai⟩).elim)⟩)
  obtain_dep ⟨t, ht, bound⟩ := ZF.omega_prefix_bound_l zf hw fn hk
  refine ⟨t, ht, fun m mx tm a ha ma => ?_⟩
  obtain_dep ⟨i, hi, ai⟩ := inj.1.2.2 a ha
  have iw := (hw.isOrdinal kp).transitive k hk i hi
  obtain_dep ⟨s, _, is'⟩ := fn.2.2 i iw
  exact (law i s).mp (hit i s is') a ha ai m mx ma
    (((hw.isOrdinal kp).mem (sub m mx)).transitive t tm s (bound i s (Or.inl hi) is'))

theorem escape_tail (hw : M.IsOmega w) (big : InfiniteReal_d M w X)
    (hk : M.mem k w) (size : M.CardinalLessOrEqual pairs L k)
    (orth : ∀ a, M.mem a L → ¬ MeetsInf_d M w X a) {i} (hi : M.mem i w) :
    ∃ m, M.mem m X ∧ M.mem i m ∧ ∀ a, M.mem a L → ¬ M.mem m a := by
  obtain_dep ⟨t, ht, cut⟩ := finite_cut Z hw big.1 hk size orth
  have ord := hw.isOrdinal kp
  rcases ord.wellOrder.linear.compare t ht i hi with eq | ti | it
  · obtain_dep ⟨m, mx, im⟩ := big.2 i hi
    exact ⟨m, mx, im, cut m mx ((Z.1.eq_of_same_members t i eq).symm ▸ im)⟩
  · obtain_dep ⟨m, mx, im⟩ := big.2 i hi
    exact ⟨m, mx, im, cut m mx ((ord.mem (big.1 m mx)).transitive i im t ti)⟩
  obtain_dep ⟨m, mx, tm⟩ := big.2 t ht
  exact ⟨m, mx, (ord.mem (big.1 m mx)).transitive t tm i it, cut m mx tm⟩

/-- Applying the one-member property to the constant row proves the
maximality clause. -/
theorem maximal_of_one_hit (hw : M.IsOmega w) (hit : OneHit_d pairs w A)
    (big : InfiniteReal_d M w X) : ∃ a, M.mem a A ∧ MeetsInf_d M w X a := by
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨R, prod⟩ := ZF.exists_cartesianProduct zf pairs w X
  obtain_dep ⟨a, ha, good⟩ := hit R (by
    intro j hj i hi k hk L sub size
    obtain_dep ⟨m, mx, im, escape⟩ := escape_tail Z hw big hk size
      (fun a h high => no ⟨a, sub a h, high⟩) hi
    obtain_dep ⟨p, pair⟩ := (pairs).total j m
    exact ⟨m, big.1 m mx, im, ⟨p, pair, (prod p).mpr ⟨j, hj, m, mx, pair⟩⟩, escape⟩)
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  refine no ⟨a, ha, fun i hi => ?_⟩
  obtain_dep ⟨m, _, im, ma, p, pair, pr⟩ := good o ho i hi
  obtain_dep ⟨x, _, y, yx, code⟩ := (prod p).mp pr
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
  exact ⟨m, yx, ma, im⟩

end Mad

end InfinitaryCombinatorics.CountableSupport

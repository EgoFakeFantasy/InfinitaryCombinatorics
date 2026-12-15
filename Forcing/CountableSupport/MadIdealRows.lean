import MillerMadValues

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

section
variable (I : kpair_convention_l.Interpretation M)

/- The ideal is the closure under finite errors of the finite unions of
the family. Both the error cutoff and the finite support are internal. -/
set_predicate IdealSmall_d / idealSmall_m (w A x) in M using I :=
  ⟪x ⊆ w ∧ ∃ L, L ⊆ A ∧ finite_sat_l(w, L) ∧ ∃ t ∈ w,
    ∀ m ∈ x, t ∈ m → ∃ a ∈ L, m ∈ a⟫

set_predicate Tight_d / tight_m (w A) in M using I :=
  ⟪∀ R, positiveRows_sat_l(w, A, R) → ∃ X, idealSmall_sat_l(w, A, X) ∧ hitsRows_sat_l(w, R, X)⟫

set_predicate FiniteBudget_d / finiteBudget_m (w A B F) in M using I :=
  ⟪F ⊆ B → ∃ L, L ⊆ A ∧ finite_sat_l(w, L) ∧ ∃ t ∈ w,
    ∀ X ∈ F, ∀ m ∈ X, t ∈ m → ∃ a ∈ L, m ∈ a⟫

end

variable {w A B F R : M.Domain}

/-- This is induction on the model's finite sets. The family F is
allowed to be new; in particular, we do not replace its elements by
an externally finite list of checked names. -/
theorem common_budget (hw : M.IsOmega w)
    (small : ∀ X, M.mem X B → IdealSmall_d pairs w A X)
    (fin : Finite_d pairs w F) (sub : M.MemberSubset F B) :
    ∃ L, M.MemberSubset L A ∧ Finite_d pairs w L ∧ ∃ t, M.mem t w ∧
      ∀ X, M.mem X F → ∀ m, M.mem m X → M.mem t m → ∃ a, M.mem a L ∧ M.mem m a := by
  let ρ := (((Definable.nilEnv w).push w).push A).push B
  let φ : UnarySchema 3 := {
    code := closedₛ finiteBudget_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read X : φ.denote ρ X ↔ FiniteBudget_d pairs w A B X :=
    readₛ finiteBudget_sat_l pairs Z.1 (ρ.push X) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices h : φ.denote ρ F from (read F).mp h sub
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ F fin
  · intro E empty
    obtain_dep ⟨o, _, ho⟩ := hw.1.1
    exact (read E).mpr (fun _ => ⟨E, fun a h => (empty a h).elim,
      ZF.finite_empty_l pairs zf hw empty, o, ho, fun x h => (empty x h).elim⟩)
  intro Y x U _ ih ins
  apply (read U).mpr
  intro ub
  obtain_dep ⟨L, la, fl, t, ht, many⟩ := (read Y).mp ih (fun y hy => ub y ((ins y).mpr (.inl hy)))
  obtain_dep ⟨_, K, ka, fk, s, hs, last⟩ := small x (ub x ((ins x).mpr (.inr rfl)))
  obtain_dep ⟨J, join⟩ := KP.exists_unionOfTwo kp L K
  have ja : M.MemberSubset J A := fun a ha => ((join a).mp ha).elim (la a) (ka a)
  have ord := hw.isOrdinal kp
  have max : ∃ u, M.mem u w ∧ ∀ m, M.mem m w → M.mem u m → M.mem t m ∧ M.mem s m := by
    rcases ord.wellOrder.linear.compare t ht s hs with eq | ts | st
    · exact ⟨t, ht, fun _ _ h => ⟨h, Z.1.eq_of_same_members t s eq ▸ h⟩⟩
    · exact ⟨s, hs, fun _ hm h => ⟨(ord.mem hm).transitive s h t ts, h⟩⟩
    exact ⟨t, ht, fun _ hm h => ⟨h, (ord.mem hm).transitive t h s st⟩⟩
  obtain_dep ⟨u, hu, bound⟩ := max
  refine ⟨J, ja, ZF.finite_union_l pairs zf hw fl fk join, u, hu, fun X hX m hm um => ?_⟩
  obtain ⟨tm, sm⟩ := bound m ((small X (ub X hX)).1 m hm) um
  rcases (ins X).mp hX with old | rfl
  · obtain_dep ⟨a, ha, ma⟩ := many X old m hm tm
    exact ⟨a, (join a).mpr (.inl ha), ma⟩
  obtain_dep ⟨a, ha, ma⟩ := last m hm sm
  exact ⟨a, (join a).mpr (.inr ha), ma⟩

/-- Positivity passes from A to any collection of its small sets. -/
theorem positive_over_small (hw : M.IsOmega w)
    (small : ∀ X, M.mem X B → IdealSmall_d pairs w A X)
    (pos : PositiveRows_d pairs w A R) : PositiveRows_d pairs w B R := by
  intro j hj i hi k hk F sub size
  obtain_dep ⟨L, la, ⟨n, hn, fl⟩, t, ht, many⟩ :=
    common_budget Z hw small (F := F) ⟨k, hk, size⟩ sub
  have ord := hw.isOrdinal kp
  have both : ∃ m, M.mem m w ∧ M.mem i m ∧ M.mem t m ∧ Entry_d M j m R ∧
      ∀ a, M.mem a L → ¬ M.mem m a := by
    rcases ord.wellOrder.linear.compare t ht i hi with eq | ti | it
    · obtain_dep ⟨m, hm, im, row, escape⟩ := pos j hj i hi n hn L la fl
      exact ⟨m, hm, im, (Z.1.eq_of_same_members t i eq).symm ▸ im, row, escape⟩
    · obtain_dep ⟨m, hm, im, row, escape⟩ := pos j hj i hi n hn L la fl
      exact ⟨m, hm, im, (ord.mem hm).transitive i im t ti, row, escape⟩
    obtain_dep ⟨m, hm, tm, row, escape⟩ := pos j hj t ht n hn L la fl
    exact ⟨m, hm, (ord.mem hm).transitive t tm i it, tm, row, escape⟩
  obtain_dep ⟨m, hm, im, tm, row, escape⟩ := both
  refine ⟨m, hm, im, row, fun X hx mx => ?_⟩
  obtain_dep ⟨a, ha, ma⟩ := many X hx m mx tm
  exact escape a ha ma

end Mad

end InfinitaryCombinatorics.CountableSupport

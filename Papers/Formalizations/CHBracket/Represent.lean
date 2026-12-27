import Formalizations.CHBracket.Separate

/-!
# Ground representatives of the continuous two-stage forcing

The representatives of a ground condition followed by a free tail
are constant almost everywhere. Every family is represented exactly,
modulo the ultrafilter.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]

def joined (r : M.Star) := (M.assemble r).choose
theorem joined_link (r : M.Star) : M.Link r (M.joined r) := (M.assemble r).choose_spec

theorem Link.unique {M : Hull κ} {r : M.Star} {p q : Iter M.W}
    (a : M.Link r p) (b : M.Link r q) : p = q := by
  apply Plan.ext
  · ext j
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [a.old,b.old]
    rw [a.later default,b.later default]
  · funext z
    rw [← M.weave_parts z,a.output,b.output]
  · ext ⟨j,ν⟩
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [a.oldDom,b.oldDom]
    rw [a.laterDom default,b.laterDom default]
  funext j ν z
  rw [← M.weave_parts z]
  rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact Chip.ext ((a.oldPay _ _ _ _).trans (b.oldPay _ _ _ _).symm)
  rw [a.laterPay,b.laterPay]

variable [M.Prepared]

def sample (r : M.Star) : Stage κ → Iter (Stage κ) :=
  (M.has_family (M.joined r)).choose

theorem sample_good (r : M.Star) : M.Good (M.sample r) :=
  (M.has_family (M.joined r)).choose_spec.1

theorem sample_rep (r : M.Star) : M.Represents (M.joined r) (M.sample r) :=
  (M.has_family (M.joined r)).choose_spec.2

theorem order {q r : M.Star} : q ≤ r ↔ ∀ᶠ i in M.U, M.sample q i ≤ M.sample r i :=
  ((M.joined_link q).le_iff (M.joined_link r)).trans ((M.sample_rep q).order (M.sample_rep r))

theorem every (f : Stage κ → Iter (Stage κ)) (good : M.Good f) : ∃ r, M.sample r =ᶠ[M.U] f := by
  obtain ⟨p,rep⟩ := M.has_up f good
  refine ⟨M.separate p,(M.sample_rep _).unique ?_⟩
  rwa [(M.joined_link _).unique (M.separated p)]

def plain (p : Iter (Stage κ)) : M.Star := Family.pair p ⊤

theorem on_constants (p : Iter (Stage κ)) : M.sample (M.plain p) =ᶠ[M.U] (fun _ => p) := by
  let q := M.joined (M.plain p)
  have h := M.joined_link (M.plain p)
  obtain ⟨S,ct,k⟩ := Controls.exists_countable p
  have move : Moves p q S M.diag := by
    refine ⟨k,⟨rfl,fun _ _ _ _ => M.diag_lt⟩,?_,?_,?_,?_⟩
    · ext j
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact (h.old i).trans (M.diag_inj.mem_set_image).symm
      refine iff_of_false (fun u => (show i ∈ (∅ : Set M.Later) from
        (h.later default _).mp u).elim) ?_
      rintro ⟨a,_,e⟩
      exact (M.earlier a i).ne e
    · ext ⟨j,ν⟩
      rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
      · exact (h.oldDom i ν).trans ((slots_inj M.diag_inj).mem_set_image).symm
      refine iff_of_false (fun u => (show (i,ν) ∈ (∅ : Set (M.Later × OmegaOne)) from
        (h.laterDom default _ _).mp u).elim) ?_
      rintro ⟨a,_,e⟩
      exact (M.earlier a.1 i).ne (Prod.mk.inj e).1
    · intro x y c i hi
      have eq : EqOn x (M.pre y) S := c
      have step := congrFun (h.output (M.pre y) (M.post y)) (M.diag i)
      rw [weave_parts,weave_old] at step
      exact (k.outputs _ _ eq hi).trans step.symm
    intro x y c i hi ν
    have eq : EqOn x (M.pre y) S := c
    have step := h.oldPay i ν (M.pre y) (M.post y)
    rw [weave_parts] at step
    rw [k.payments _ _ eq]
    exact step.symm
  have : Countable S := ct.to_subtype
  exact (M.sample_rep _).unique ⟨_,ct.image M.diag,
    (M.all_countable fun a : S => M.proj_diag a.val).mono fun _ e =>
      move.reverse (fun i hi => e ⟨i,hi⟩)⟩

theorem restricts {r : M.Star} {p : Iter (Stage κ)} :
    r.base ≤ p ↔ ∀ᶠ i in M.U, M.sample r i ≤ p := by
  have eq := M.on_constants p
  rw [← Family.below_pair (q := r),M.order]
  exact ⟨fun h => (h.and eq).mono fun _ u => u.1.trans_eq u.2,
    fun h => (h.and eq).mono fun _ u => u.1.trans_eq u.2.symm⟩

theorem over_base (r : M.Star) : ∀ᶠ i in M.U, M.sample r i ≤ r.base := M.restricts.mp le_rfl

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

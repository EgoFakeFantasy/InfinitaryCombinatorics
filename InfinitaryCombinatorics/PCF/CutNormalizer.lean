import InfinitaryCombinatorics.PCF.UniversalReaders

/-!
# Normalize low profiles on the exceptional heights of each original cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}

def clipCut (y : ℕ → Point δ → Cardinal.{u}) (A : Point δ → ℕ)
    (r : ℕ) (l : Point δ) : Cardinal.{u} := y (min r (A l)) l

/-- For each fixed cut the agreement is on the original cofinite
ladder. We do not intersect these large sets over all cuts. -/
theorem LowCutLayer.clip_eq (p : LowCutLayer k S i R e y A) (r : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l => y r l = clipCut y A r l :=
  ((Ideal.finiteSet ℕ).pushforward e).eventually_mono (p.sweep.1 r) fun l h' =>
    congrArg (fun n => y n l) (min_eq_left h'.le).symm

theorem LowCutLayer.clip_rows (p : LowCutLayer k S i R e y A) :
    LowCutRows k i R e (clipCut y A) := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have hj : D.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hr (r l) : (clipCut y A r l).IsRegular := p.rows.regular _ _
  refine ⟨hr,fun _ _ => p.rows.low _ _,?_,?_⟩
  · intro r ρ hρ
    exact D.eventually_mono (D.eventually_and (p.rows.large r ρ hρ) (p.clip_eq r))
      fun _ hl => hl.1.trans_eq hl.2
  intro r
  exact tcf_of_eventual_eq (p.rows.regular r) (hr r) hj
    (true_length_regular (p.rows.regular r) hj (p.rows.actual r)) (p.clip_eq r)
    (p.rows.actual r)

end InfinitaryCombinatorics.PCF

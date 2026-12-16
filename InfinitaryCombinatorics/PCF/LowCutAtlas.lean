import InfinitaryCombinatorics.PCF.LowCutRows

/-!
# One progressive ambient set for the chosen low profiles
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
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- An auxiliary array for a *single* system of generators. The
extra row at i supplies the true horizontal readings as labels. -/
structure LowCutAtlas (k : Point δ → Cardinal.{u}) (i : Point δ) (R : ℕ)
    (e : ℕ → Point δ) (v : ℕ → Point δ → Cardinal.{u})
    (A : Point δ × ℕ → Cardinal.{u}) : Prop where
  regular : ∀ x, (A x).IsRegular
  prog : ∀ x, #(Point δ × ℕ) < A x
  size : ∀ x, #(Point δ) < A x
  agree : ∀ r, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => v r j = A (j,r)
  anchor : ∀ r, A (i,r) = finStep (k i) (R+r+1)

theorem LowCutRows.atlas (w : LowCutRows k i R e v)
    (hu : ℵ₀ < δ) (hk : δ < k i) (he : ∀ m, e m < i) :
    ∃ A, LowCutAtlas k i R e v A := by
  classical
  let A (x : Point δ × ℕ) :=
    if x.1 = i then finStep (k i) (R+x.2+1) else max (Order.succ δ) (v x.2 x.1)
  have hr (x) : (A x).IsRegular ∧ δ < A x := by
    unfold A
    split
    · exact ⟨finStep_regular (hu.trans hk).le _,hk.trans (lt_finStep_succ _ _)⟩
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (v x.2 x.1) with h|h
    · rw [max_eq_right h]
      exact w.regular _ _
    rw [max_eq_left h]
    exact isRegular_succ hu.le
  have hi : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,hi]
    exact (mul_le_mul' le_rfl hu.le).trans_eq (mul_eq_self hu.le)
  refine ⟨A,fun x => (hr x).1,fun x => hp.trans_lt (hr x).2,
    fun x => hi.trans_lt (hr x).2,?_,fun r => if_pos rfl⟩
  intro r
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hx : J.Eventually fun j => j < i := (Ideal.finiteSet ℕ).eventually_of_forall he
  apply J.eventually_mono (J.eventually_and hx (w.large r _ hk))
  intro j hj
  simp only [A,if_neg hj.1.ne,max_eq_right (Order.succ_le_of_lt hj.2)]

end InfinitaryCombinatorics.PCF

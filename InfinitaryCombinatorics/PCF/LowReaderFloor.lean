import InfinitaryCombinatorics.PCF.GateSaturation

/-!
# All low rows escape every chosen owner floor at once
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

theorem LowCutLayer.capped_floor {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
    (p : LowCutLayer k S i R e y A) (hg : StrictMono k) (m : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun l =>
      ∀ r ≤ A l + 1, k (e m) < cutProfile y A r l := by
  let D := (Ideal.finiteSet ℕ).pushforward e
  have ha : D.Eventually fun l => ∀ r ≤ A l, k (e (max m r)) < y r l := by
    apply capped_saturation (Z := A) (P := fun r l => k (e (max m r)) < y r l)
    · exact fun r => p.rows.large r _ (hg (p.sites (max m r)).2)
    intro V hv hd g hdv hbd
    apply V.eventually_mono (V.eventually_and (hdv m)
      (p.sweep.2 _ hv.1 hd g hdv hbd).1)
    intro l h'
    rw [max_eq_right h'.1.le]
    exact h'.2
  apply D.eventually_mono ha
  intro l hl r hr
  have ht (n) (hn : n ≤ A l) : k (e m) < y n l :=
    (hg.monotone (p.increasing.monotone (le_max_left m n))).trans_lt (hl _ hn)
  cases r with
  | zero => exact ht _ le_rfl
  | succ n => exact ht n (Nat.le_of_succ_le_succ hr)

/-- There is no dependence on a preselected inner height. -/
theorem LowCutAssembly.owner_floor (z : LowCutAssembly k S i R e x v H q)
    (hg : StrictMono k) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (M : Point δ → ℕ) :
    (K.fubini (innerCutLaw x)).Eventually fun l =>
      ∀ r ≤ H (q l) l + 1, k (x (q l) (M (q l))) < cutProfile (v (q l)) (H (q l)) r l := by
  have hm : K.Eventually (range e) :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall mem_range_self)
  apply K.eventually_mono hm
  intro j hj
  apply (innerCutLaw x j).eventually_mono ((innerCutLaw x j).eventually_and
    (z.cells j hj) ((z.layers j hj).capped_floor hg (M j)))
  intro l hl
  rw [hl.1.1]
  exact hl.2

end InfinitaryCombinatorics.PCF

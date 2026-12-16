import InfinitaryCombinatorics.PCF.CutSpineLength

/-!
# Witnesses for all three scale parameters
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
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem SplitRowLength.scales (h : SplitRowLength k i a n e x q B K D τ)
    (hr : ∀ l, ℵ₀ ≤ k l) :
    ∃ (s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1)))
      (Y : Point τ → Section D) (F : Point τ → Section (fun l => finStep (k l) (a+n+1))),
      (∀ j ∈ range e, RowScale (innerCutLaw x j) (s j)) ∧
      RowScale K Y ∧ RowScale (K.fubini (innerCutLaw x)) F := by
  have ha (l) := finStep_regular (hr l) (a+n)
  haveI (j : Point δ) : Nonempty (Point (finStep (k j) (a+n+1))) := point_nonempty (ha j)
  choose! s hs using fun j hj => row_scale_exists ha (h.law.inner j hj) (h.inner j hj)
  obtain ⟨Y,hY⟩ := row_scale_exists h.regular h.law.proper h.outer
  obtain ⟨F,hF⟩ := row_scale_exists ha h.law.proper_flat h.flat
  exact ⟨s,Y,F,hs,hY,hF⟩

theorem SplitRowLength.nu_lt (h : SplitRowLength k i a n e x q B K D τ)
    (m : ℕ) (hm : m < a+n) : finStep (k i) (m+1) < τ :=
  ((finStep_strictMono _) (Nat.succ_lt_succ hm)).trans_le h.bound

end InfinitaryCombinatorics.PCF

import InfinitaryCombinatorics.PCF.EscapeSplit

/-!
# The low diagonal on genuine owner-escaping extensions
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

theorem LowCutAssembly.escape_low (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (hu : U.IsProper) (hle : (K.fubini (innerCutLaw x)).Le U)
    (hz : U.Eventually fun l => g l ≤ H (q l) l)
    (hg : ∀ M : Point δ → ℕ, U.Eventually fun l => M (q l) < g l) :
    HasTrueCofinality (frame (horizontalRow k 0) (U.pushforward q)) (length τ) ↔
      HasTrueCofinality (frame (fun l => v (q l) (g l) l) U) (length τ) := by
  let Z := {l | g l ≤ H (q l) l}
  let D (j) := escapeGate (innerCutLaw x j) g Z
  have w := z.split hj he
  have w' := w.escape_split (Z := Z) hu hle hz hg
  have hl := w.escape_le (Z := Z) hle hz hg
  have ha (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hb (l) := (z.layers (q l) (z.addr l)).rows.regular (g l) l
  apply w'.extension_iff hu hl ha hb
  intro j hj'
  have y := z.layers j hj'.1
  have hc : (D j).Eventually fun l => q l = j := w'.cells j hj'
  have hh : (D j).Eventually fun l => g l ≤ H j l := by
    apply (D j).eventually_mono ((D j).eventually_and hc (escapeGate_in _ _ _))
    intro l h'
    rw [← h'.1]
    exact h'.2
  have ht := (y.sweep.2 _ hj'.2 (escapeGate_le _ _ _)
    g (escapeGate_diverges _ _ _) hh).2
  exact tcf_of_eventual_eq (fun l => y.rows.regular (g l) l) hb hj'.2 (ha j)
    ((D j).eventually_mono hc fun l h' => congrArg (fun p => v p (g l) l) h'.symm) ht

end InfinitaryCombinatorics.PCF

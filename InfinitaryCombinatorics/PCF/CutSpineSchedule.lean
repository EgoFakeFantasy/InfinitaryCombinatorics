import InfinitaryCombinatorics.PCF.CutSpineLaw

/-!
# The actual inner lengths at all owners on the original row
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

theorem OrderedCutSpine.schedule (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (n : ℕ) :
    ∃ D : Point δ → Cardinal.{u}, (∀ j, (D j).IsRegular) ∧
      (∀ j ∈ range e, D j = B j (n+1)) ∧
      ∀ j ∈ range e, HasTrueCofinality
        (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j)) := by
  classical
  let D (j : Point δ) := if j ∈ range e then B j (n+1) else Order.succ (k j)
  have eq (j) (hj : j ∈ range e) : D j = B j (n+1) := if_pos hj
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j)) := by
    rw [eq j hj]
    obtain ⟨t,b,p⟩ := w.layers j hj
    exact p.actual (n+1)
  refine ⟨D,?_,eq,ht⟩
  intro j
  by_cases hj : j ∈ range e
  · exact true_length_regular (fun l => finStep_regular (h.aleph l) (a+n))
      (Ideal.finiteSet_isProper.pushforward (x j)) (ht j hj)
  simpa only [D,if_neg hj] using isRegular_succ (h.aleph j)

/-- All three scales below have their actual lengths certified here;
the convention off the owner range is immaterial. -/
structure SplitRowLength (k : Point δ → Cardinal.{u}) (i : Point δ) (a n : ℕ)
    (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ)
    (B : Point δ → ℕ → Cardinal.{u}) (K : Ideal (Point δ))
    (D : Point δ → Cardinal.{u}) (τ : Cardinal.{u}) : Prop where
  law : SplitLaw K (innerCutLaw x) (range e) q
  owner : ∀ j ∈ range e, D j = B j (n+1)
  regular : ∀ j, (D j).IsRegular
  inner : ∀ j ∈ range e, HasTrueCofinality
    (frame (fun l => finStep (k l) (a+n+1)) (innerCutLaw x j)) (length (D j))
  outer : HasTrueCofinality (frame D K) (length τ)
  flat : HasTrueCofinality
    (frame (fun l => finStep (k l) (a+n+1)) (K.fubini (innerCutLaw x))) (length τ)
  bound : finStep (k i) (a+n+1) ≤ τ
  total : τ.IsRegular

end InfinitaryCombinatorics.PCF

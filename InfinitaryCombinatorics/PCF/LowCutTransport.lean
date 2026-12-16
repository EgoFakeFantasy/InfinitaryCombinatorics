import InfinitaryCombinatorics.PCF.LowCutSubstitution

/-!
# True cofinality equivalence for arbitrary original height selectors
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

/-- Includes mixed, not necessarily divergent, selectors and the
terminal. The law is fixed before any of these selectors. -/
theorem LowCutAssembly.transport (z : LowCutAssembly k S i R e x v H q)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (h : Point δ → ℕ) (τ : Cardinal.{u}) :
    HasTrueCofinality (frame (fun j => horizontalRow k (aboveSlot R (h j) j) j) K) (length τ) ↔
    HasTrueCofinality (frame (cutSubstitute v H q h) (K.fubini (innerCutLaw x))) (length τ) := by
  have w := z.split hj he
  have ha (j) : (horizontalRow k (aboveSlot R (h j) j) j).IsRegular :=
    rowArray_regular hk (j,_)
  have hb (l) := (z.bound h l).1
  obtain ⟨Φ,hΦ⟩ := w.order ha hb (z.inner h)
  exact hΦ.tcf hj w.proper_flat ha hb

theorem LowCutAssembly.actual {T : Set (Point δ)}
    (z : LowCutAssembly k S i R e x v H q) (p : FirstGapLadder k μ T i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hj : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    HasTrueCofinality (frame (cutSubstitute v H q (fun _ => 0)) (K.fubini (innerCutLaw x)))
      (length (c 0)) ∧
    ∀ n, HasTrueCofinality
      (frame (cutSubstitute v H q (fun _ => a+n+1)) (K.fubini (innerCutLaw x)))
      (length (c (R+n+1))) := by
  refine ⟨(z.transport hk hj he _ _).mp (p.toStationRowLadder.slot_extension hk hj he 0),?_⟩
  intro n
  apply (z.transport hk hj he _ _).mp
  have ht := p.toStationRowLadder.slot_extension hk hj he (R+n+1)
  simpa only [aboveSlot,show a+(R+n)+1 = R+(a+n)+1 by omega] using ht

end InfinitaryCombinatorics.PCF

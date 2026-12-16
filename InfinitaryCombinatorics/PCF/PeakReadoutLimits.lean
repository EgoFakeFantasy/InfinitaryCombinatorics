import InfinitaryCombinatorics.PCF.PeakJointLaw

/-!
# Limits of readouts with the same true value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
/-- Transfer along ideal extension, using the individual generator tests.
The larger ideal need not be ultra. -/
theorem JechSystem.readout_extend {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    (hK : K.IsProper) (hJ : J.IsProper) (hl : K.Le J) (r : I → A)
    (ht : HasTrueCofinality (frame (a ∘ r) K) (length τ)) :
    HasTrueCofinality (frame (a ∘ r) J) (length τ) := by
  obtain ⟨he,hv⟩ := (h.readout_iff hr hp hi hK r).mp ht
  exact (h.readout_iff hr hp hi hJ r).mpr ⟨hl _ he,fun ν hn => hl _ (hv ν hn)⟩

/-- The outer ideal may have arbitrarily many coordinates. This is
not an appeal to a theorem about equal factors requiring a small outer
domain. The limit is taken on the *same* inner domain. -/
theorem JechSystem.readout_fubini {A : Type u} {a : A → Cardinal.{u}}
    {B : Cardinal.{u} → Set A} (h : JechSystem a B)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, #A < a t) (hi : ∀ t, #I < a t)
    {Y : Type*} {D : Ideal Y} {V : Y → Ideal I} (hD : D.IsProper)
    (hv : ∀ y, (V y).IsProper) (r : I → A)
    (ht : ∀ y, HasTrueCofinality (frame (a ∘ r) (V y)) (length τ)) :
    HasTrueCofinality (frame (a ∘ r) (D.fubini V)) (length τ) := by
  have hK : (D.fubini V).IsProper := by
    intro hs
    exact hD.not_eventually_of_forall_not (P := fun y => (V y).Small (fun _ => True))
      (fun y => hv y) hs
  have ha (y : Y) := (h.readout_iff hr hp hi (hv y) r).mp (ht y)
  exact (h.readout_iff hr hp hi hK r).mpr
    ⟨D.eventually_of_forall fun y => (ha y).1,
     fun ν hn => D.eventually_of_forall fun y => (ha y).2 ν hn⟩

end InfinitaryCombinatorics.PCF

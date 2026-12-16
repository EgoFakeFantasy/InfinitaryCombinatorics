import InfinitaryCombinatorics.PCF.ReturnTrueSlots

/-!
# Lengths of all the prescribed split systems on this returned ladder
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
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

theorem ReturnedCutSpine.flat_high (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ht : HasTrueCofinality (frame (fun l => finStep (k l) (a+n+1))
      (K.fubini (innerCutLaw x))) (length τ)) : B i (n+1) ≤ τ := by
  obtain ⟨σ,hσ,_,hs⟩ := w.true_slot hk he (n+1)
  exact hσ.trans_eq (unique_tcf _ hs ht)

theorem ReturnedCutSpine.floor (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (p : SplitRowLength k i a n e x q B K D τ) :
    finStep (k t) (a+n+1) ≤ τ ∧ omegaStep (k i) < τ := by
  have h := w.flat_high hk he p.flat
  exact ⟨(w.self.lower n).trans h,
    ((lt_finStep_succ _ _).trans_le (w.self.late n).1).trans_le h⟩

end InfinitaryCombinatorics.PCF

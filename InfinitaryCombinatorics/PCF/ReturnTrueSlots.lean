import InfinitaryCombinatorics.PCF.ChooseReturnSpine

/-!
# The genuine terminal and every genuine late row stay high on the same sum law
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

theorem ReturnedCutSpine.true_slot (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (n : ℕ) :
    ∃ τ, B i n ≤ τ ∧
      HasTrueCofinality (frame (fun j => B j n) K) (length τ) ∧
      HasTrueCofinality (frame (fun l => sourceSchedule k a l n)
        (K.fubini (innerCutLaw x))) (length τ) := by
  have hl := w.split hk.1 he
  have hr (j) := (w.input.labels j n).1
  have hs (j) := (w.input.factors j n).1
  have ht (j) (hj : j ∈ range e) : HasTrueCofinality
      (frame (fun l => sourceSchedule k a l n) (innerCutLaw x j)) (length (B j n)) := by
    obtain ⟨u,d,h⟩ := w.layers j hj
    exact h.actual n
  obtain ⟨τ,_,hv⟩ := ultra_tcf_indexed hr hk
  obtain ⟨Φ,hΦ⟩ := hl.order hr hs ht
  exact ⟨τ,w.returned.lower K hk he n τ hv,hv,(hΦ.tcf hk.1 hl.proper_flat hr hs).mp hv⟩

theorem ReturnedCutSpine.terminal (w : ReturnedCutSpine k μ S T i t a R e x q B b)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ τ, omegaStep (omegaStep (k i)) < τ ∧ B i 0 ≤ τ ∧
      HasTrueCofinality (frame (fun j => B j 0) K) (length τ) ∧
      HasTrueCofinality (frame (horizontalRow k 0) (K.fubini (innerCutLaw x))) (length τ) := by
  obtain ⟨τ,hb,hK,hW⟩ := w.true_slot hk he 0
  exact ⟨τ,w.self.higher.trans_le hb,hb,hK,hW⟩

end InfinitaryCombinatorics.PCF

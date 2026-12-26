import Formalizations.CHBracket.Fill

/-!
# Protecting the base while fulfilling a tail requirement

A request on one base face arrives with a stronger base. Paste that
strengthening into the base chart, and switch tail families only on
the original clopen face.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

theorem untag_cont (T : Finset Λ) (n : ℕ) : Continuous (untag T n) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ T
  · simp only [untag,ite_eq_left h]
    exact continuous_pi fun k => (continuous_apply (k+n)).comp (continuous_apply i)
  simp only [untag,ite_eq_right h]
  exact continuous_apply _

theorem untag_tag (T : Finset Λ) {n : ℕ} (a : Λ → Word n) (x) :
    untag T n (tag T a x) = x := by
  funext i
  by_cases h : i ∈ T <;> simp [untag,tag,h]

omit [LinearOrder Λ] in
theorem fits_flat (T : Finset Λ) {n : ℕ} (a : Λ → Word n) : Flat (Fits T a) := by
  intro x
  have h : Fits T (fun i => clip n (x i)) x := fun _ _ => rfl
  refine h.near.mono fun y k => propext ?_
  exact ⟨fun u i hi => (k i hi).symm.trans (u i hi),fun u i hi => (k i hi).trans (u i hi)⟩

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

variable {U : Finset Λ}

def onBase (p : Family D E ⊤) (U : Finset Λ) (a : Assignment U n) :=
  p.rebase (p.base.part_le U (full a))

theorem onBase_le (p : Family D E ⊤) (a : Assignment U n) : p.onBase U a ≤ p := rebase_le _

theorem onBase_tail (p : Family D E ⊤) (a : Assignment U n) (x) :
    (p.onBase U a).tail x = p.tail (tag U (full a) x) :=
  congrArg p.tail (p.base.chart.inj (apply_pull (p.base.part_le U (full a)) x))

def Both (U : Finset Λ) (S : Finset Γ) (n : ℕ) (p q : Family D E ⊤) :=
  Plan.Pure (U,n) p.base q.base ∧ Family.Pure (S,n) p q

theorem Both.sub (h : Both U S n p q) : q ≤ p := h.2.sub

theorem Both.trans (u : Both U S n p q) (v : Both U S n q r) :
    Both U S n p r := ⟨u.1.trans v.1,u.2.trans v.2⟩

theorem Both.keep (h : Both U S n p q) (a : Assignment U n) (b : Assignment S n) :
    (q.onBase U a).face S b ≤ (p.onBase U a).face S b :=
  rebase_mono (h.2.keep (full b)) (q.base.part_le U (full a)) (p.base.part_le U (full a))
    (h.1.keep _)

variable [OrderBot Λ] [WellFoundedLT Λ]

theorem paste_base (a : Assignment U n) (h : Family.Pure (S,n) p r)
    (l : r.base ≤ Plan.face U a p.base) :
    ∃ q, Both U S n p q ∧ Family.Pure (S,n) r (q.onBase U a) := by
  obtain ⟨c,cp,cr⟩ := Plan.paste_one p.base a r.base l
  let f := pull cr ∘ untag U n
  obtain ⟨q,e,u,v⟩ := select r p c ((tri_pull cr).cont.comp (untag_cont U n))
    (tri_pull cp.sub).cont (fits_flat U (full a))
  have b : q.base ≤ p.base := e.le.trans cp.sub
  have d (x) : pull b x = pull cp.sub x := p.base.chart.inj (by rw [apply_pull,apply_pull,e])
  have lq : (q.onBase U a).base ≤ r.base := by
    change Plan.face U a q.base ≤ r.base
    rw [e]
    exact cr
  have eq (x) : pull lq x = pull cr x := by
    apply r.base.chart.inj
    rw [apply_pull,apply_pull]
    exact congrArg (fun t : Full D => (Plan.face U a t).f x) e
  refine ⟨q,⟨by rw [e]; exact cp,⟨b,fun x => ?_⟩⟩,⟨lq,fun x => ?_⟩⟩
  · rw [d]
    by_cases k : Fits U (full a) x
    · have m : pull cp.sub x = pull (base_mono h.sub) (f x) := by
        apply p.base.chart.inj
        rw [apply_pull,apply_pull,show f x = pull cr (untag U n x) from rfl,apply_pull]
        change c.f x = c.f (tag U (full a) (untag U n x))
        rw [k.inverse]
      rw [m]
      exact (h.tail _).trans (u x k _)
    exact v x k _
  rw [onBase_tail,eq]
  have t := u _ (tag_fits U (full a) x) (S,n)
  simpa only [Function.comp_apply,untag_tag] using t

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical

import InfinitaryCombinatorics.PCF.ReceiverAccumulation

/-!
# A terminal block forced by an accumulation inside a single omega step
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def ArrivesInBlock (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∃ s ≥ t, σ = horizontalRow k 0 s ∧
    ∀ ξ < omegaStep (k s), IsCofinal {n ∈ Z | ξ < c (n+1) ∧
      ∃ q ≥ t, c (n+1) = finStep (k q) (a+n+1) ∧ omegaStep (k q) = omegaStep (k s)}

theorem ReceiverAccumulation.blocks (r : ReceiverAccumulation c σ χ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hy : χ < μ)
    (hgap : ¬ ∀ ξ < χ, omegaStep ξ < χ) : ArrivesInBlock k t a c σ Z := by
  push Not at hgap
  obtain ⟨ξ,hξ,hh⟩ := hgap
  have block (n : ℕ) (hn : ξ < c (n+1)) (hχ : c (n+1) < χ) :
      ∃ q ≥ t, c (n+1) = finStep (k q) (a+n+1) ∧ omegaStep (k q) = χ := by
    obtain ⟨q,hq,he⟩ := p.address n (hχ.trans hy)
    have hx : ξ < omegaStep (k q) := (hn.trans_eq he).trans (finStep_lt_omegaStep _ _)
    have hk : k q < χ := (lt_finStep_succ _ _).trans (he.symm.trans_lt hχ)
    exact ⟨q,hq,he,le_antisymm (omegaStep_le hk r.singular)
      (hh.trans (omegaStep_le hx (omegaStep_singular (h.aleph q))))⟩
  obtain ⟨n,hn,_⟩ := r.frequent ξ hξ 0
  obtain ⟨s,hst,_,he⟩ := block _ hn.2.1 hn.2.2
  have hσ : σ = horizontalRow k 0 s := by
    change σ = Order.succ (omegaStep (k s))
    refine le_antisymm (r.bound.trans_eq ?_) (Order.succ_le_of_lt (he.trans_lt r.smaller))
    exact (congrArg pseudopower he.symm).trans (h.vertical s)
  refine ⟨s,hst,hσ,fun ν hν b => ?_⟩
  obtain ⟨m,hm,hb⟩ := r.frequent (max ξ ν) (max_lt hξ (hν.trans_eq he)) b
  obtain ⟨q,hq,hc,ho⟩ := block m (max_lt_iff.mp hm.2.1).1 hm.2.2
  exact ⟨m,⟨hm.1,(max_lt_iff.mp hm.2.1).2,q,hq,hc,ho.trans he.symm⟩,hb⟩

end InfinitaryCombinatorics.PCF

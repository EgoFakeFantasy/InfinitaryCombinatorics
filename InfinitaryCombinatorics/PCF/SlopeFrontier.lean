import InfinitaryCombinatorics.PCF.SlopeEscape

/-!
# A genuine arithmetic obstruction to recovering a whole wedge
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

structure SlopeFrontier (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (e : ℕ → Point δ) (a : ℕ) (r : Point δ → ℕ → Point δ × ℕ)
    (τ χ : Cardinal.{u}) : Prop where
  width : lift.{u} Invariants.boundingNumber ≤ χ.ord.cof ∧
    χ.ord.cof ≤ lift.{u} Invariants.dominatingNumber
  bound : χ ≤ τ
  gap : omegaSquareStep (k i) < χ ∧ (χ ≤ k t ∨ omegaSquareStep (k t) < χ)
  closed : ∀ ξ < χ, omegaSquareStep ξ < χ
  leak : SlopeLeak k e a r χ
  singulars : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
    Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν ∧ ∀ j, ν ≠ omegaStep (k j)

theorem slope_square_closed (hc : ℵ₀ < χ.ord.cof)
    (hs : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular) (ξ : Cardinal.{u}) (hξ : ξ < χ) :
    omegaSquareStep ξ < χ := by
  have hb (n : ℕ) : omegaStep^[n] ξ < χ := by
    induction n with
    | zero => exact hξ
    | succ n hn =>
      obtain ⟨ν,hl,hu,hm⟩ := hs _ hn
      rw [Function.iterate_succ_apply']
      exact (omegaStep_le hl hm).trans_lt hu
  let f (n : ULift.{u} ℕ) := omegaStep^[n.down] ξ
  have hsup : (⨆ m, f m) < χ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0] using hc) (fun m => hb m.down)
  exact lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := f) Cardinal.bddAbove_of_small (ULift.up n)) hsup

theorem SlopeSite.alternative (hs : SlopeSite e a r)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hb : SlabBasis (rowArray k) r ((Ideal.finiteSet ℕ).pushforward e) G τ) :
    (∃ d, HasTrueCofinality
      (frame (rowArray k) (heightSlab ((Ideal.finiteSet ℕ).pushforward e) r d)) (length τ)) ∨
      ∃ χ, SlopeFrontier k i t e a r τ χ := by
  rcases hb.alternatives with hgood|⟨b,V,f,z⟩
  · exact Or.inl hgood
  obtain ⟨θ,χ,_,v,hlo,hhi,hc,hχ,_,hf,hco⟩ := z.cut p.increasing.injective
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  have hwide (x : Point δ × ℕ) : ℵ₀ < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (h.aleph j).trans_lt ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (h.aleph j).trans_lt (lt_finStep_succ _ _)
  have hT : #(range e ×ˢ (univ : Set ℕ)) ≤ ℵ₀ :=
    le_aleph0_iff_set_countable.mpr ((countable_range e).prod countable_univ)
  have hsing (ξ) (hξ : ξ < χ) := z.singulars hwide hT hs.thin hc' hχ hf hco hξ
    (univ : Set (Point δ → ℕ)) (fun d =>
      ⟨d,mem_univ _,((Ideal.finiteSet ℕ).pushforward e).eventually_of_forall fun _ => le_rfl⟩)
  have hm : ∀ ξ < χ, ∃ ν, ξ < ν ∧ ν < χ ∧ ν.IsSingular := by
    intro ξ hξ
    obtain ⟨ν,h1,h2,h3,_⟩ := hsing ξ hξ
    exact ⟨ν,h1,h2,h3⟩
  have hclose := slope_square_closed hc' hm
  have hl := hs.leak p.increasing.injective z hf hco
  refine Or.inr ⟨χ,by rw [hc]; exact ⟨hlo,hhi⟩,hχ,
    ⟨hclose _ (hl.above p h hc'),(le_or_gt χ (k t)).imp_right (hclose _)⟩,hclose,hl,?_⟩
  intro ξ hξ
  obtain ⟨ν,h1,h2,h3,h4,_,hr,hpp⟩ := hsing ξ hξ
  refine ⟨ν,h1,h2,h3,h4,hr,hpp,fun j hj => ?_⟩
  obtain ⟨η,hη,hη',_⟩ := hm ν h2
  rw [hj,h.vertical] at hpp
  rw [hj] at hη
  exact hη'.not_ge (hχ.trans (hpp.trans (Order.succ_le_of_lt hη)))

end InfinitaryCombinatorics.PCF

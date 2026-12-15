import InfinitaryCombinatorics.PCF.GammaProduct

/-! A small-support cofinality bound is equivalent to bounding every
true cofinality for complete ideals concentrating on such a support. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ θ τ : Cardinal.{u}}

theorem strict_scale_of_tcf (hr : ∀ i, (a i).IsRegular)
    (ht : HasTrueCofinality (frame a J) (length τ)) (hτ : τ.IsRegular) :
    Nonempty (PointwiseStrictScale (frame a J) (length τ)) := by
  classical
  obtain ⟨s⟩ := ht.hasScaleWitness
  have hd : (frame a J).PointwiseStrictDirectedBelow τ := by
    intro T hT f
    change T → Section a at f
    have up (t : T) : ∃ b : Section a, ∀ i, f t i < b i := by
      obtain ⟨b,hb⟩ := section_bound hr (ι := Point 1)
        (fun i => (mk_ord_toType _).trans_lt (one_lt_aleph0.trans_le (hr i).aleph0_le))
        (fun _ => f t)
      exact ⟨b,hb (Ordinal.ToType.mk ⟨0,by simp⟩)⟩
    choose b hb using up
    choose p hp using fun t => s.cofinal (b t)
    obtain ⟨z,hz⟩ := strict_bound hτ hT p
    refine ⟨s.seq z,fun t => ?_⟩
    have le := (frame a J).eventuallyLe_trans (hp t) (s.eventuallyLe_of_lt (hz t))
    apply J.eventually_mono le
    intro i h
    change b t i ≤ (s.seq z : Section a) i at h
    exact ⟨(hb t i).le.trans h,(lt_of_lt_of_le (hb t i) h).not_ge⟩
  obtain ⟨v⟩ := pointwiseStrictDominatingSequence_of_directedBelow hτ hd s.seq
  refine ⟨⟨v.seq,v.increasing,fun f => ?_⟩⟩
  obtain ⟨x,hx⟩ := s.cofinal f
  exact ⟨x,(frame a J).eventuallyLe_trans hx
    (J.eventually_mono (v.dominates x) fun _ h => h.1)⟩

theorem gamma_cofinal_iff (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hμ : ℵ₀ ≤ μ) (θ : Cardinal.{u}) :
    (∃ D : Set (Section a), #D ≤ μ ∧ GammaCofinal a θ σ D) ↔
    ∀ (J : Ideal I) (S : Set I) (ν : Cardinal.{u}), J.IsProper →
      SetIdeal.CompleteBelow J σ → #S ≤ θ → J.Eventually (· ∈ S) → ν.IsRegular →
      HasTrueCofinality (frame a J) (length ν) → ν ≤ μ := by
  classical
  constructor
  · rintro ⟨D,hD,h⟩ J S ν hj hc hS he hν ht
    by_contra! hlt
    obtain ⟨s⟩ := strict_scale_of_tcf hr ht hν
    choose p hp' using fun d : D => s.cofinal d.val
    obtain ⟨z,hz⟩ := strict_bound hν (hD.trans_lt hlt) p
    let g : Section a := s.seq z
    have small (d : D) : J.Small (fun i => g i ≤ d.val i) := by
      have ev := (frame a J).eventuallyLe_eventuallyPointwiseLt_trans
        (hp' d) (s.increasing (hz d))
      exact J.subset_small ev fun _ h' hle => hle.2 h'
    obtain ⟨F,hf,hc'⟩ := h g S hS
    have bad : J.Small (· ∈ S) := by
      apply J.subset_small (hc hf (fun d : F => {i | g i ≤ d.val.val i})
        (fun d => small d.val))
      intro i hi
      obtain ⟨d,hd,hdi⟩ := hc' i hi
      exact mem_iUnion.mpr ⟨⟨d,hd⟩,hdi⟩
    exact hj (J.subset_small (J.union_small bad he) fun i _ => Classical.em (i ∈ S))
  · intro h
    rcases gamma_alternative hr hp hs hμ θ with h' | ⟨J,S,ν,hj,hc,hS,he,hl,hν,⟨s⟩⟩
    · exact h'
    · exact (hl.not_ge (h J S ν hj hc hS he hν (tcf_of_scale a hν (s.toScale hj)))).elim

end InfinitaryCombinatorics.PCF

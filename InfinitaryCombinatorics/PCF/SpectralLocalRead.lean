import InfinitaryCombinatorics.PCF.ContinuousCuts

/-!
# A reader with only local closure

The continuous-cut argument of `ContinuousCuts.read_continuous_cut`
still works if every stage closes just modulo a fixed ideal. This makes
it possible to run the readers on overlapping supports.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {δ τ : Cardinal.{u}}

/-- The exceptional set can be different at every stage. No completeness
of the ideal is used. -/
theorem read_local_cut {J : Ideal I} {τ : Cardinal.{u}}
    (hd : δ.IsRegular) (hi : #I < δ) (ht : τ.IsRegular) (hl : δ < τ)
    (s : PointwiseStrictScale (frame a J) (length τ)) :
    ∃ (e : Point τ → Section a) (F : Section a → Section a),
      ∀ (r : Point δ → Section a) (c : Section a),
        (∀ i, ContinuousCut (fun t => r t i) (c i)) →
        (∀ t, J.Eventually fun i => F (r t) i < c i) →
        ∃ z, J.Eventually fun i => e z i = c i := by
  classical
  let f : Point τ → Section a := s.seq
  let U (z : Point τ) (v : Section a) :=
    ∀ y : Point τ, y < z → J.Eventually fun i => f y i < v i
  let L (z : Point τ) (v : Section a) :=
    U z v ∧ ∀ w, U z w → J.Eventually fun i => v i ≤ w i
  have pick (z : Point τ) : ∃ v, (∃ w, L z w) → L z v := by
    by_cases hz : ∃ w, L z w
    · exact ⟨hz.choose,fun _ => hz.choose_spec⟩
    exact ⟨s.seq z,fun h => (hz h).elim⟩
  choose e he' using pick
  choose rnk hRank using fun v : Section a => s.cofinal v
  let rank : Section a → Point τ := rnk
  refine ⟨e,fun v => s.seq (rank v),?_⟩
  intro r c hc hcl
  obtain ⟨b,hb⟩ := strict_bound ht ((mk_ord_toType _).trans_lt hl)
    (fun t => rank (r t))
  obtain ⟨z,hz,hmin⟩ := wellFounded_lt.has_min
    {z : Point τ | ∀ t, rank (r t) < z} ⟨b,hb⟩
  have hcut : L z c := by
    constructor
    · intro y hy
      have hy' : ∃ t, y ≤ rank (r t) := by
        by_contra! hn
        exact hmin y hn hy
      obtain ⟨t,hy'⟩ := hy'
      rcases hy'.eq_or_lt with rfl | h
      · exact hcl t
      exact J.eventually_mono (J.eventually_and (s.increasing h) (hcl t)) fun i hi =>
        (show f y i ≤ f (rank (r t)) i from hi.1.1).trans_lt hi.2
    · intro v hv
      obtain ⟨t,ht'⟩ := ContinuousCut.catch_below hd hi hc v
      apply J.eventually_mono (J.eventually_and (hRank (r t))
        (hv _ (hz t)))
      exact fun i h => le_of_not_gt fun hn =>
        (ht' t le_rfl i hn).not_ge ((show r t i ≤ f (rank (r t)) i from h.1).trans h.2.le)
  have he : L z (e z) := he' z ⟨c,hcut⟩
  exact ⟨z,J.eventually_mono (J.eventually_and (he.2 c hcut.1) (hcut.2 _ he.1))
    fun _ h => le_antisymm h.1 h.2⟩

end InfinitaryCombinatorics.PCF

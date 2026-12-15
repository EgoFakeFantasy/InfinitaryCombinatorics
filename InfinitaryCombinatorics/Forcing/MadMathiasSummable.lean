import InfinitaryCombinatorics.Forcing.MadMathiasRows
import InfinitaryCombinatorics.Forcing.MadMillerUnbounded

/-!
# Bi-embeddability of tall summable Mathias algebras

Chodounský–Guzmán–Hrušák, arXiv:1501.02400, Theorem 8.
All proper tall summable ideals have mutually completely embeddable
dual-filter Mathias algebras. We transfer destruction witnesses, both
below a nonzero Boolean value and at the top. We do not identify the
algebras up to isomorphism (Question 9).
-/

namespace InfinitaryCombinatorics.Forcing.MadMathias
open Set SetIdeal MadMiller
open scoped NNReal

abbrev SeriesOrder (u : ℕ → ℝ≥0) := Poset (smallFamily (summableIdeal u)) univ
abbrev SeriesAlgebra (u : ℕ → ℝ≥0) := Completion (SeriesOrder u)

variable {u v : ℕ → ℝ≥0}

theorem series_projection (u : ℕ → ℝ≥0) (pv : (summableIdeal v).IsProper)
    (tv : Tall (summableIdeal v)) :
    ∃ π : SeriesOrder v → SeriesOrder u, IsProjection π := by
  obtain ⟨d,_⟩ := summable_rows u pv tv
  have gen (w : ℕ → ℝ≥0) : generatedIdeal (smallFamily (summableIdeal w)) =
      summableIdeal w :=
    generated_small fun _ hf => (weight_submeasure w).exh_fin ((weight_submeasure w).finite_exh hf)
  have a : Nonempty (SuccessiveRB (generatedIdeal (smallFamily (summableIdeal u)))
      (generatedIdeal (smallFamily (summableIdeal v)))) := by
    rw [gen,gen]
    exact ⟨d⟩
  obtain ⟨D⟩ := a
  exact ⟨_,foldRows_projection D⟩

/-- CGH Theorem 8. The hypotheses in the other direction are
needed only for the reverse embedding. -/
theorem series_embedding (u : ℕ → ℝ≥0) (pv : (summableIdeal v).IsProper)
    (tv : Tall (summableIdeal v)) :
    ∃ e : CompleteLatticeHom (SeriesAlgebra u) (SeriesAlgebra v), Function.Injective e := by
  obtain ⟨_,h⟩ := series_projection u pv tv
  exact ⟨h.embed,h.injective⟩

theorem series_biembedding (pu : (summableIdeal u).IsProper) (tu : Tall (summableIdeal u))
    (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v)) :
    (∃ e : CompleteLatticeHom (SeriesAlgebra u) (SeriesAlgebra v), Function.Injective e) ∧
    (∃ e : CompleteLatticeHom (SeriesAlgebra v) (SeriesAlgebra u), Function.Injective e) :=
  ⟨series_embedding u pv tv,series_embedding v pu tu⟩

private theorem lift_miss (e : CompleteLatticeHom (SeriesAlgebra u) (SeriesAlgebra v))
    {K : SetIdeal ℕ} {p : SeriesAlgebra u} (h : Destroys K p) : Destroys K (e p) := by
  obtain ⟨z,hi,hz⟩ := h
  refine ⟨e ∘ z,?_,fun a ha => ?_⟩
  · simpa only [infiniteValue,Function.comp_apply,map_iSup,map_iInf]
      using OrderHomClass.mono e hi
  simpa only [finiteOn,Function.comp_apply,map_iSup,map_iInf,map_compl']
    using OrderHomClass.mono e (hz a ha)

/-- A local witness is sent to a local witness for the very same
old ideal. In particular this applies to the generated ideal of
any given MAD family. -/
theorem series_mad_local (pu : (summableIdeal u).IsProper) (tu : Tall (summableIdeal u))
    (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v)) (K : SetIdeal ℕ) :
    (∃ p : SeriesAlgebra u, p ≠ ⊥ ∧ Destroys K p) ↔
      ∃ p : SeriesAlgebra v, p ≠ ⊥ ∧ Destroys K p := by
  obtain ⟨⟨e,he⟩,⟨f,hf⟩⟩ := series_biembedding pu tu pv tv
  constructor
  · rintro ⟨p,hp,h⟩
    exact ⟨e p,fun k => hp (he (k.trans (map_bot e).symm)),lift_miss e h⟩
  rintro ⟨q,hq,h⟩
  exact ⟨f q,fun k => hq (hf (k.trans (map_bot f).symm)),lift_miss f h⟩

theorem series_mad_top (pu : (summableIdeal u).IsProper) (tu : Tall (summableIdeal u))
    (pv : (summableIdeal v).IsProper) (tv : Tall (summableIdeal v)) (K : SetIdeal ℕ) :
    Destroys K (⊤ : SeriesAlgebra u) ↔ Destroys K (⊤ : SeriesAlgebra v) := by
  obtain ⟨⟨e,_⟩,⟨f,_⟩⟩ := series_biembedding pu tu pv tv
  constructor
  · intro h
    simpa only [map_top] using lift_miss e h
  intro h
  simpa only [map_top] using lift_miss f h

end InfinitaryCombinatorics.Forcing.MadMathias

import InfinitaryCombinatorics.InnerModel.DiagonalCuts

/-! # Escaping a small subfamily

This part is a ZFC lower bound independent of the core model. A
subfamily of size below the cofinality has a common cut. Hence the
range of the diagonal function along a cofinal sequence escapes it.
The same range works for every such subfamily.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w κ d θ σ P F D : M.Domain}

theoremₛ commonCut (cf : M.IsCofinality I d κ) (index : M.IsSetInjectionFromTo I F P κ)
    (sizes : ∀ Y, M.mem Y P → Smaller I Y κ) (sub : M.MemberSubset D P)
    (small : Smaller I D d) :
    ∃ b, M.mem b κ ∧ ∀ a, M.mem a κ → M.mem b a → ∀ Y, M.mem Y D → AtCut I F Y a := by
  obtain_dep ⟨_, seq⟩ := cf.hasCofinalSequence
  let lim := seq.isLimitOrdinal
  let φ : BinarySchema 1 := ⟨closedₛ atCut_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have read Y i : φ.denote ρ Y i ↔ AtCut I F Y i := readₛ atCut_sat_l I Z.1 ..
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := D) (Y := κ) (by
    intro Y m
    have yp := sub Y m
    obtain_dep ⟨i, ik, cut⟩ := entersCut C lim index yp (sizes Y yp)
    exact ⟨i, ik, (read Y i).mpr cut⟩)
  obtainₛ R, ran := ⟪ranₛ(f)⟫ via Z, fn
  have rk : M.MemberSubset R κ := fun i m =>
    ((ran i).mp m).elim fun _ h => fn.output_mem_of_pairMember h
  obtain_dep ⟨ν, nd, dn⟩ := small
  have rn := ZF.range_size_l I Z (cf.1.1.mem nd) dn fn ran
  obtain_dep ⟨b, bk, bound⟩ := (ZF.small_subset_bounded_l I Z cf rk nd rn).exists_bound
  refine ⟨b, bk, ?_⟩
  intro a ak ba Y m
  obtain_dep ⟨i, _, edge⟩ := fn.2.2 Y m
  have ia : M.mem i a := by
    rcases bound i ((ran i).mpr ⟨Y, edge⟩) with eq | ib
    · exact eq.symm ▸ ba
    exact (lim.1.mem ak).transitive b ba i ib
  exact AtCut.mono C ((read Y i).mp (pick Y i edge)) ((lim.1.mem ak).transitive i ia)

theoremₛ strictLower (hw : M.IsOmega w) (ck : M.IsCardinal I κ)
    (cf : M.IsCofinality I d κ) (dk : M.mem d κ)
    (dt : M.mem d θ) (sd : M.MemberSubset σ d)
    (cov : StrictFamily I κ θ σ P) : ¬ M.CardinalLessOrEqual I P κ := by
  rintro ⟨F, index⟩
  have wk := dj_singular_uncountable_l Z hw (μ := κ) ⟨ck, d, dk, cf⟩
  obtain_dep ⟨g, gn, outside⟩ := chooseOutside C hw ⟨ck, wk⟩ index
  obtain_dep ⟨q, seq⟩ := cf.hasCofinalSequence
  have qn := seq.isSetFunctionFromTo
  obtainₛ f, fn, graph := ⟪g ∘ q⟫ via qn, gn
  obtainₛ X, ran := ⟪ranₛ(f)⟫ via Z, fn
  have xk : M.MemberSubset X κ := fun x m =>
    ((ran x).mp m).elim fun _ h => fn.output_mem_of_pairMember h
  have xd := ZF.range_size_l I Z cf.1.1
    (ZF.exists_inclusionInjection Z I (source := d) (fun _ h => h)) fn ran
  obtain_dep ⟨D, sub, ⟨ν, ns, dn⟩, covers⟩ := cov.2 X xk ⟨d, dt, xd⟩
  obtain_dep ⟨b, bk, below⟩ := commonCut C cf index (fun Y m => (cov.1 Y m).2)
    sub ⟨ν, sd ν ns, dn⟩
  obtain_dep ⟨R, image, un⟩ := seq.isLimit.2.2
  obtain_dep ⟨a, ar, ba⟩ := (un b).mp bk
  obtain_dep ⟨i, ia⟩ := (image a).mp ar
  have ak := qn.output_mem_of_pairMember ia
  obtain_dep ⟨x, _, ax⟩ := gn.2.2 a ak
  have xx := (ran x).mpr ⟨i, (graph i x).mpr ⟨qn.input_mem_of_pairMember ia, a, ia, ax⟩⟩
  obtain_dep ⟨Y, yd, xy⟩ := covers x xx
  exact outside a x ax Y (sub Y yd) (below a ak ba Y yd) xy

/-- Passing from non-injectivity into the base to the Hartogs lower bound
uses choice inside the given model. -/
theoremₛ hartogsLower {t X} (next : M.IsHartogsNumber I t κ)
    (large : ¬ M.CardinalLessOrEqual I X κ) : M.CardinalLessOrEqual I t X := by
  obtain_dep ⟨β, card, e⟩ := ZFC.cardinal_rep_l I C X
  have sub : M.MemberSubset t β := by
    rcases KP.ordinal_trichotomy_l k next.1 card.1 with eq | tb | bt
    · exact eq ▸ fun _ h => h
    · exact card.1.transitive t tb
    obtain ⟨_, a⟩ := e.symm Z I
    obtain ⟨_, b⟩ := (next.2 _ card.1).mp bt
    exact (large (ZF.exists_compositionInjection Z I a.1 b)).elim
  obtainₛ _, inc := ⟪t ↪ β⟫ using I via sub
  obtain ⟨_, j⟩ := e
  exact ZF.exists_compositionInjection Z I inc j.1

end InfinitaryCombinatorics.DoddJensen

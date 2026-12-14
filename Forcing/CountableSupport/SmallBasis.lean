import RowSeparative

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω D V E P κ : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Basis_d / basis_m (D V κ E) in M using I :=
  ⟪E ⊆ D ∧ Formula.satisfies_cardinalLessOrEqual_iff(E, κ) ∧
    (∀ p ∈ D, ∃ q, below_sat_l(D, V, D, q, p) ∧ q ∈ E)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate HasBasis_d / hasBasis_m (D V κ) in M using I :=
  ⟪∃ E, basis_sat_l(D, V, κ, E)⟫

/-- Select a single representative from each inhabited class. All
representatives for a given code must have the required refinement
property, but need not be equivalent to one another. -/
theorem small_refiners {X n} (ord : M.IsOrdinal κ)
    (size : M.CardinalLessOrEqual pairs X κ) (φ : BinarySchema n) (ρ : Env M n)
    (cover : ∀ p, M.mem p D → ∃ t, M.mem t X ∧ (∃ q, M.mem q D ∧ φ.denote ρ t q) ∧
      ∀ r, M.mem r D → φ.denote ρ t r → Below_d M D V D r p) :
    HasBasis_d pairs D V κ := by
  obtain_dep ⟨W, un⟩ := KP.exists_unionOfTwo kp X D
  obtain_dep ⟨R, _, rel⟩ := ZF.exists_setRelationOn_of_denote zf pairs φ ρ W
  let ψ : UnarySchema 2 := { code := closedₛ .existsE (.conj (.mem .newest (.bound 2))
    (entry_m (.bound 1) .newest (.bound 3))) }
  let η := ((Definable.nilEnv R).push R).push D
  have read t (ht : M.mem t X) : ψ.denote η t ↔ ∃ q, M.mem q D ∧ φ.denote ρ t q := by
    have view : ψ.denote η t ↔ ∃ q, M.mem q D ∧ Entry_d M t q R := by
      simp only [schema_eval, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, entry_sat_l M Z.1]
      rfl
    exact view.trans ⟨fun ⟨q, hq, tq⟩ => ⟨q, hq, ((rel t q).mp tq).2.2⟩,
      fun ⟨q, hq, h⟩ => ⟨q, hq, (rel t q).mpr ⟨(un t).mpr (Or.inl ht), (un q).mpr (Or.inr hq), h⟩⟩⟩
  obtain_dep ⟨Y, hy⟩ := ZF.separation_exists_d zf ψ η X
  obtain_dep ⟨G, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := Y) (Y := D)
    (fun t ht => (read t ((hy t).mp ht).1).mp ((hy t).mp ht).2)
  obtain_dep ⟨E, range⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨f, hf⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset Y X from fun t ht => ((hy t).mp ht).1)
  obtain_dep ⟨g, hg⟩ := size
  refine ⟨E, fun q hq => ?_, small_range Z ord (ZF.exists_compositionInjection zf pairs hf hg)
    fn.1 fn.2.1 range, fun p hp => ?_⟩
  · obtain_dep ⟨t, tq⟩ := (range q).mp hq
    exact fn.output_mem_of_pairMember tq
  obtain_dep ⟨t, ht, ex, good⟩ := cover p hp
  obtain_dep ⟨r, hr, tr⟩ := fn.2.2 t ((hy t).mpr ⟨ht, (read t ht).mpr ex⟩)
  exact ⟨r, good r hr (law t r tr), (range r).mpr ⟨t, tr⟩⟩

variable (M : Structure.{u}) in
set_predicate FirstRange_d / firstRange_m (Y F) in M :=
  ⟪∀ x, x ∈ Y ↔ ∃ n a t, entry_sat_l(n, a, F) ∧ kpair_sat_l(a, x, t)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SmallNonempty_d / smallNonempty_m (ω Y) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(Y, ω) ∧ (∃ x, x ∈ Y)⟫

/-- Count nonempty countable traces by the same code space as real
names. Use the first projections so that no filler can enlarge a trace. -/
theorem small_traces (hw : M.IsOmega ω) (power : M.IsPowerSetOf P ω)
    (card : M.IsCardinalOf pairs κ P) (inf : M.IsInfiniteCardinal pairs ω κ)
    (size : M.CardinalLessOrEqual pairs E κ) :
    ∃ X, M.CardinalLessOrEqual pairs X κ ∧ ∀ Y, M.MemberSubset Y E →
      M.CardinalLessOrEqual pairs Y ω → (∃ t, M.mem t Y) → M.mem Y X := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs E P
  obtain_dep ⟨C, space⟩ := ZF.exists_functionSpace zf pairs ω W
  obtain_dep ⟨k, cap⟩ := code_size Z hw power card inf size prod space
  obtain_dep ⟨Q, all⟩ := ZF.exists_powerSet zf E
  let η := (Definable.nilEnv ω).push ω
  let ψ : UnarySchema 1 := { code := closedₛ smallNonempty_m (.bound 1) .newest }
  have sm Y : ψ.denote η Y ↔ SmallNonempty_d pairs ω Y :=
    readₛ smallNonempty_sat_l pairs Z.1 (η.push Y) (.bound 1) .newest
  obtain_dep ⟨X, hx⟩ := ZF.separation_exists_d zf ψ η Q
  let ρ := Definable.nilEnv C
  let φ : BinarySchema 0 := { code := closedₛ firstRange_m (.bound 1) .newest }
  have read Y F : φ.denote ρ Y F ↔ FirstRange_d M Y F :=
    readₛ firstRange_sat_l M Z.1 ((ρ.push Y).push F) (.bound 1) .newest
  obtain_dep ⟨G, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := C) (by
    intro Y hy
    obtain ⟨yq, h⟩ := (hx Y).mp hy
    obtain_dep ⟨cnt, t, ht⟩ := (sm Y).mp h
    obtain_dep ⟨U, pu⟩ := ZF.exists_cartesianProduct zf pairs Y P
    have uw : M.MemberSubset U W := by
      intro a ha
      obtain_dep ⟨x, xy, z, zp, xz⟩ := (pu a).mp ha
      exact (prod a).mpr ⟨x, (all Y).mp yq x xy, z, zp, xz⟩
    obtain_dep ⟨F, en, _, onto⟩ := encode Z power pu ⟨t, ht⟩ E (fun _ h => h) cnt
    refine ⟨F, (space F).mpr (en.mono_target_l pairs uw), (read Y F).mpr (fun x => ⟨?_, ?_⟩)⟩
    · intro xy
      obtain_dep ⟨n, a, z, _, na, xz, _⟩ := onto x xy
      exact ⟨n, a, z, na, xz⟩
    · rintro ⟨n, a, z, na, xz⟩
      obtain_dep ⟨y, yy, u, _, yu⟩ := (pu a).mp (en.output_mem_of_pairMember na)
      exact (kpair_injective_l M yu xz).1 ▸ yy)
  have inj : M.IsSetInjectionFromTo pairs G X C := by
    refine ⟨fn, fun Y Z' F yf zf' => ?_⟩
    exact Z.1.eq_of_same_members Y Z' fun x =>
      (((read Y F).mp (law Y F yf)) x).trans (((read Z' F).mp (law Z' F zf')) x).symm
  refine ⟨X, ZF.exists_compositionInjection zf pairs inj cap, fun Y sub cnt ne => ?_⟩
  obtain_dep ⟨t, ht⟩ := ne
  exact (hx Y).mpr ⟨(all Y).mpr sub, (sm Y).mpr ⟨cnt, t, ht⟩⟩

end InfinitaryCombinatorics.CountableSupport

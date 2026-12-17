import TraceMaster

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ γ F K D V b E X Y p q : M.Domain}

/-- Predensity for a later tag suffices to compare any earlier pair
of projections. This is where separativity of the prefix is needed. -/
theorem trace_compare (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (hp : M.mem p D) (hq : M.mem q D)
    (sub : M.MemberSubset X γ) (tags : ∀ z, M.mem z Y → Tag_d pairs X E F K p z)
    (hits : PredenseTrace_d M D V X Y q)
    {i j B R x y} (hi : M.mem i γ) (jx : M.mem j X) (ij : M.MemberSubset i j)
    (hb : Entry_d M i B F) (hr : Entry_d M i R K) (sep : Separative_d M B R)
    (qx : M.IsRestrictionOf pairs x q i) (py : M.IsRestrictionOf pairs y p i) :
    Entry_d M x y R := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have O := (sys.stages γ D V hd hv).order
  have link := sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)
  have mem {r a} (h : M.mem r D) (rest : M.IsRestrictionOf pairs a r i) : M.mem a B := by
    obtain_dep ⟨z, hz, rz⟩ := link.restrict r h
    exact rz.eq Z.1 rest ▸ hz
  have hy := mem hp py
  apply sep x (mem hq qx) y hy
  intro a ha ax
  obtain_dep ⟨v, va, vq⟩ := splice_below Z link hq qx ha ax
  obtain_dep ⟨d, tag, u, uv, ud⟩ := hits j jx v ⟨va.1, va.2.1, vq⟩
  obtain_dep ⟨z, zd, zy⟩ := tag
  obtain_dep ⟨j', _, d', _, zd', C, S, t, hc, hs, dc, pt, dt⟩ := tags z zy
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M zd zd'
  have big := sys.links j γ C S D V hc hs hd hv (ord.transitive.memberSubset (sub j jx))
  have small := sys.links i j B R C S hb hr hc hs ij
  obtain_dep ⟨t', ht, pt'⟩ := big.restrict p hp
  have eq := pt'.eq Z.1 pt
  subst t'
  have ty : M.IsRestrictionOf pairs y t i := by
    refine ⟨py.1, fun k s => ?_⟩
    rw [py.2 k s, pt.2 k s]
    exact ⟨fun h => ⟨h.1, ij k h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have dy := (big.order d y dc (small.mem y hy)).mpr
    ((sys.stages j C S hc hs).order.trans d t y dc ht (small.mem y hy) dt (small.below t y ht ty))
  obtain_dep ⟨w, hw, uw⟩ := link.restrict u uv.1
  exact ⟨w, hw, link.mono u a w a uv.1 (link.mem a ha) uw (self_restrict Z (link.rows a ha))
    (O.trans u v a uv.1 va.1 (link.mem a ha) uv.2.2 va.2.2),
    link.mono u y w y uv.1 (link.mem y hy) uw (self_restrict Z (link.rows y hy))
      (O.trans u d y uv.1 (big.mem d dc) (link.mem y hy) ud dy)⟩

theorem trace_refines (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {F' K'} (cut : M.IsRestrictionOf pairs K' K γ)
    (lim : Row_limit_d pairs true ω γ F' K' γ D V)
    (sep : ∀ i, M.mem i γ → RowSep_d M F K i)
    (hp : M.mem p D) (hq : M.mem q D)
    (sub : M.MemberSubset X γ) (cof : ∀ i, M.mem i γ → ∃ j, M.mem j X ∧ M.MemberSubset i j)
    (tags : ∀ z, M.mem z Y → Tag_d pairs X E F K p z)
    (hits : PredenseTrace_d M D V X Y q) : Below_d M D V D q p := by
  refine ⟨hq, fun eq => KP.mem_irrefl_d kp D (eq ▸ hq), (lim.relation q p).mpr ⟨hq, hp, ?_⟩⟩
  intro i R ir x y qx py
  obtain ⟨hi, hr⟩ := (cut.2 i R).mp ir
  obtain_dep ⟨B, hb⟩ := (sys.conditions.2.2 i).mp ((sys.relations.2.2 i).mpr ⟨R, hr⟩)
  obtain_dep ⟨j, jx, ij⟩ := cof i hi
  exact trace_compare Z sys hd hv hp hq sub tags hits hi jx ij hb hr (sep i hi _ _ hb hr) qx py

theorem zero_basis {κ F' K'} {countable : Bool} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal pairs ω κ) (cut : M.IsRestrictionOf pairs K' K γ)
    (lim : Row_limit_d pairs countable ω γ F' K' γ D V)
    (ne : ¬ ∃ i, M.mem i γ) : HasBasis_d pairs D V κ := by
  let φ : BinarySchema 0 := { code := closedₛ Formula.extensionalEq .newest .newest }
  let η := Definable.nilEnv D
  apply small_refiners Z inf.1.1 inf.2 φ η
  intro p hp
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  refine ⟨o, ho, ⟨p, hp, (Formula.satisfies_extensionalEq_iff_eq Z.1 ((η.push o).push p)
    .newest .newest).mpr rfl⟩, fun r hr _ => ⟨hr, fun eq => KP.mem_irrefl_d kp D (eq ▸ hr),
    (lim.relation r p).mpr ⟨hr, hp, ?_⟩⟩⟩
  intro i R ir
  exact (ne ⟨i, ((cut.2 i R).mp ir).1⟩).elim

/-- At limits of countable cofinality the traces, rather than arbitrary
sequences of names, give a small family of refiners. -/
theorem limit_basis {κ P} (hw : M.IsOmega ω) (power : M.IsPowerSetOf P ω)
    (card : M.IsCardinalOf pairs κ P) (inf : M.IsInfiniteCardinal pairs ω κ)
    (size : M.CardinalLessOrEqual pairs γ κ) (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {F' K'} (cut : M.IsRestrictionOf pairs K' K γ)
    (lim : Row_limit_d pairs true ω γ F' K' γ D V)
    (sep : ∀ i, M.mem i γ → RowSep_d M F K i)
    (den : PrefixDensity pairs γ F K κ) (proper : Proper_d pairs ω D V D)
    (supp : Row_system_supp_d pairs true ω F) : HasBasis_d pairs D V κ := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  by_cases ne : ∃ i, M.mem i γ
  · by_cases bounded : ∀ X, M.MemberSubset X γ → M.CardinalLessOrEqual pairs X ω →
        ∃ α, M.mem α γ ∧ M.MemberSubset X α
    · exact bounded_basis Z hw inf size sys hd hv den supp bounded
    obtain_dep ⟨X, bad⟩ := Classical.not_forall.mp bounded
    obtain ⟨sub, bad⟩ := Classical.not_imp.mp bad
    obtain ⟨cnt, bad⟩ := Classical.not_imp.mp bad
    have cof : ∀ i, M.mem i γ → ∃ j, M.mem j X ∧ M.MemberSubset i j := by
      intro i hi
      apply Classical.byContradiction
      intro no
      refine bad ⟨i, hi, fun j hj => ?_⟩
      rcases ord.wellOrder.linear.compare i hi j (sub j hj) with eq | ij | ji
      · exact (no ⟨j, hj, fun k h => (eq k).mp h⟩).elim
      · exact (no ⟨j, hj, (ord.mem (sub j hj)).transitive.memberSubset ij⟩).elim
      exact ji
    obtain_dep ⟨E, ed, cap, cover⟩ := basis_union Z hw inf size sys hd hv den
    obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs X E
    obtain_dep ⟨i, incl⟩ := ZF.exists_inclusionInjection zf pairs sub
    obtain_dep ⟨f, len⟩ := size
    have small := ZF.infinite_product_l pairs zf hw inf
      (ZF.exists_compositionInjection zf pairs incl len) cap prod
    obtain_dep ⟨C, bound, codes⟩ := small_traces Z hw power card inf small
    let η := (((Definable.nilEnv D).push D).push V).push X
    let φ : BinarySchema 3 := {
      code := closedₛ predenseTrace_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have read Y q : φ.denote η Y q ↔ PredenseTrace_d M D V X Y q :=
      readₛ predenseTrace_sat_l M Z.1 ((η.push Y).push q) (.bound 4) (.bound 3)
        (.bound 2) (.bound 1) .newest
    apply small_refiners Z inf.1.1 bound φ η
    intro p hp
    obtain_dep ⟨Y, q, yw, count, tags, hq, hits⟩ :=
      make_trace Z hw sys hd hv proper hp sub cnt ed cover prod
    obtain_dep ⟨a, ha⟩ := ne
    obtain_dep ⟨j, jx, _⟩ := cof a ha
    obtain_dep ⟨d, pair, _⟩ := hits j jx q (below_refl_l (sys.stages γ D V hd hv).order hq
      (fun eq => KP.mem_irrefl_d kp D (eq ▸ hq)))
    obtain_dep ⟨z, _, hz⟩ := pair
    exact ⟨Y, codes Y yw count ⟨z, hz⟩, ⟨q, hq, (read Y q).mpr hits⟩,
      fun r hr h => trace_refines Z sys hd hv cut lim sep hp hr sub cof tags ((read Y r).mp h)⟩
  exact zero_basis Z hw inf cut lim ne

end InfinitaryCombinatorics.CountableSupport

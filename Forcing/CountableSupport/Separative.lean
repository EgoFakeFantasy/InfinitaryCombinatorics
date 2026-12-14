import OmegaTwo

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable (M : Structure.{u}) in
set_predicate Separative_d / separative_m (A T) in M :=
  ⟪∀ p ∈ A, ∀ q ∈ A, (∀ r ∈ A, entry_sat_l(r, p, T) →
    ∃ u ∈ A, entry_sat_l(u, r, T) ∧ entry_sat_l(u, q, T)) → entry_sat_l(p, q, T)⟫

variable {ω A T top : M.Domain}

/-- Strengthen to the cone through an arbitrary node. Splitting in any
common extension then forces that node to belong to the second tree. -/
theorem Miller.separative (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top) :
    Separative_d M A T := by
  intro p hp q hq cmp
  have edge := pos.2.2.2
  refine (edge p q).mpr ⟨hp, hq, fun w hw' => ?_⟩
  obtain_dep ⟨r, hr, sub, guide⟩ := cone Z hw pos hp hw'
  obtain_dep ⟨u, hu, ur, uq⟩ := cmp r hr ((edge r p).mpr ⟨hr, hp, sub⟩)
  obtain_dep ⟨s, hs, _⟩ := ((pos.2.1 u).mp hu).2.1
  exact ((edge u q).mp uq).2.2 w (reaches Z hw pos hu hs
    (((pos.2.1 p).mp hp).1.1 w hw') (fun z hz _ => guide z (((edge u r).mp ur).2.2 z hz)))

namespace Mathias

include Z in
theorem stem_constraints (pos : Poset_d pairs ω A T top)
    {u p v b s a} (uv : KPair_d M u v b) (ps : KPair_d M p s a) (up : Entry_d M u p T) :
    M.MemberSubset s v ∧ ∀ i, M.mem i v → M.mem i s ∨ M.mem i a := by
  obtain_dep ⟨_, _, v', b', s', a', uv', ps', sv, _, allowed⟩ := (pos.2.2.1 u p).mp up
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M uv uv'
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ps ps'
  exact ⟨sv, allowed⟩

/-- A point of the second stem cannot be omitted by shrinking the first
reservoir. Conversely every reservoir point can be put in the stem. -/
theorem separative (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top) :
    Separative_d M A T := by
  intro p hp q hq cmp
  obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
  obtain_dep ⟨t, c, qt, valid⟩ := (pos.1 q).mp hq
  have allowed {r v b} (hr : M.mem r A) (rp : Entry_d M r p T) (rv : KPair_d M r v b)
      (i) (hi : M.mem i v) : M.mem i t ∨ M.mem i c := by
    obtain_dep ⟨u, hu, ur, uq⟩ := cmp r hr rp
    obtain_dep ⟨w, d, uw, _⟩ := (pos.1 u).mp hu
    exact (stem_constraints Z pos uw qt uq).2 i ((stem_constraints Z pos uw rv ur).1 i hi)
  have ts : M.MemberSubset t s := by
    intro i hi
    obtain_dep ⟨j, succ, _⟩ := hw.1.2 i (valid.1 i hi)
    obtain_dep ⟨d, cut⟩ := KP.difference_exists_d kp j a
    have am : Almost M ω a d := by
      refine ⟨i, valid.1 i hi, fun x hx ix => (cut x).mpr ⟨hx, ?_⟩⟩
      · intro xj
        rcases (succ x).mp xj with xi | eq
        · exact KP.mem_irrefl_d kp i (((hw.isOrdinal kp).mem (valid.1 i hi)).transitive _ xi _ ix)
        · exact KP.mem_irrefl_d kp i ((Z.1.eq_of_same_members x i eq) ▸ ix)
    obtain_dep ⟨e, ok, ea, ed⟩ := trim Z hw pool am
    obtain_dep ⟨r, rs⟩ := (pairs).total s e
    have hr := (pos.1 r).mpr ⟨s, e, rs, ok⟩
    obtain_dep ⟨u, hu, ur, uq⟩ := cmp r hr ((pos.2.2.1 _ _).mpr
      ⟨hr, hp, s, e, s, a, rs, ps, fun _ h => h, ea, fun _ h => Or.inl h⟩)
    obtain_dep ⟨w, f, uw, _⟩ := (pos.1 u).mp hu
    rcases (stem_constraints Z pos uw rs ur).2 i ((stem_constraints Z pos uw qt uq).1 i hi) with h | h
    · exact h
    · exact (((cut i).mp (ed i h)).2 succ.predecessor_mem).elim
  refine (pos.2.2.1 p q).mpr ⟨hp, hq, s, a, t, c, ps, qt, ts, ?_, ?_⟩
  · intro i hi
    obtain_dep ⟨r, v, b, hr, rp, rv, iv⟩ := append_point Z hw pos hp ps pool hi
    rcases allowed hr rp rv i iv with h | h
    · exact (KP.mem_irrefl_d kp i (pool.2.2.2.2 i (ts i h) i hi)).elim
    · exact h
  · exact allowed hp ((pos.2.2.1 _ _).mpr ⟨hp, hp, s, a, s, a, ps, ps, fun _ h => h,
      fun _ h => h, fun _ h => Or.inl h⟩) ps

end Mathias

variable {κ P : M.Domain}

/-- The bound uses all finite sequences computed by the factor model. -/
theorem Miller.size_le (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (power : M.IsPowerSetOf P ω) (cap : M.CardinalLessOrEqual pairs P κ) :
    M.CardinalLessOrEqual pairs A κ := by
  obtain_dep ⟨S, space, i, hi⟩ := ZF.fseq_countable_space_l pairs zf hw (X := ω)
    (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
  obtain_dep ⟨Q, pq⟩ := ZF.exists_powerSet zf S
  obtain_dep ⟨g, hg⟩ := ZF.power_injection_l pairs zf pq power hi
  have sub : M.MemberSubset A Q := fun x hx => (pq x).mpr fun s hs =>
    (space s).mpr ((pos.1 s).mp (((pos.2.1 x).mp hx).1.1 s hs))
  obtain_dep ⟨h, hh⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨k, hk⟩ := cap
  obtain_dep ⟨j, hj⟩ := ZF.exists_compositionInjection zf pairs hh hg
  exact ZF.exists_compositionInjection zf pairs hj hk

theorem Mathias.size_le (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (power : M.IsPowerSetOf P ω) (inf : M.IsInfiniteCardinal pairs ω κ)
    (cap : M.CardinalLessOrEqual pairs P κ) : M.CardinalLessOrEqual pairs A κ := by
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs P P
  obtain_dep ⟨g, hg⟩ := ZF.infinite_product_l pairs zf hw inf cap cap prod
  have sub : M.MemberSubset A W := by
    intro p hp
    obtain_dep ⟨s, a, ps, pool⟩ := (pos.1 p).mp hp
    exact (prod p).mpr ⟨s, (power s).mpr pool.1, a, (power a).mpr pool.2.1, ps⟩
  obtain_dep ⟨h, hh⟩ := ZF.exists_inclusionInjection zf pairs sub
  exact ZF.exists_compositionInjection zf pairs hh hg

end InfinitaryCombinatorics.CountableSupport

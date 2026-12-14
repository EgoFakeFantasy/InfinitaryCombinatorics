import SplitTransport

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω S R b δ F K γ D V B T : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U
local_alias "earlier" => extension_l M zf B T B (fun p => M.mem p B ∧ U p)

/-- The families in the quotient are the two check names, without closure
under new supersets, countable intersections or new sequences. -/
def PreservedAt (ω S R b D V : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ e : M.Domain → (later).Domain,
    (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
    Survive (later) (e ω) (e S) (e R)

theorem preserved_iff (base : M.mem b D) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    PreservedAt Z ω S R b D V U ↔ Survive (later) (e ω) (e S) (e R) := by
  refine ⟨?_, fun h => ⟨e, chk, h⟩⟩
  rintro ⟨i, checks, survive⟩
  have eq : i = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf base a
    exact qval_unique_l (checks a s cs) (chk a s cs)
  exact eq ▸ survive

theorem prefix_checks {j} (h : PrefixMap Z B T D V U j)
    (sys : Row_system_d pairs δ F K b) {α} (hb : Entry_d M α B F) (ht : Entry_d M α T K)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    ∃ i : M.Domain → (earlier).Domain,
      (∀ a s, Check_d M b a s → Qval_d M B T B (fun p => M.mem p B ∧ U p) s (i a)) ∧
      ∀ a, j (i a) = e a := by
  have st := sys.stages α B T hb ht
  obtain_dep ⟨p, hp⟩ := h.generic.inhabited
  have base := h.generic.upward p b hp st.base (st.top p (h.generic.proper p hp).1)
  obtain_dep ⟨i, check, _, _⟩ := check_map_l st.order zf h.generic base
  refine ⟨i, check, fun a => ?_⟩
  obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base a
  exact qval_unique_l (h.names _ _ (check a s cs)) (chk a s cs)

/-- Loss of either property persists, including across successor rows. -/
theorem preserved_prefix (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {α} (ha : M.mem α γ) (hb : Entry_d M α B F) (ht : Entry_d M α T K)
    (surv : PreservedAt Z ω S R b D V U) :
    PreservedAt Z ω S R b B T (fun p => M.mem p B ∧ U p) := by
  obtain_dep ⟨e, chk, final⟩ := surv
  have link := sys.links α γ B T D V hb ht hd hv (ord.transitive.memberSubset ha)
  obtain_dep ⟨j, h⟩ := prefix_model Z (sys.stages α B T hb ht).order
    (sys.stages γ D V hd hv).order link gen
  obtain_dep ⟨i, check, comm⟩ := prefix_checks Z h sys hb ht e chk
  refine ⟨i, check, reflect_survival j h.injective h.full ?_⟩
  rw [comm, comm, comm]
  exact final

/-- At a limit where reals are read early, testing cofinally many rows
suffices. The good rows need not be an internal set. -/
theorem survival_limit (sys : Row_system_d pairs δ F K b) (ord : M.IsOrdinal γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (read : Reads Z ω γ F K b D V U) (ground : Survive M ω S R) :
    PreservedAt Z ω S R b D V U ↔
      ∀ α, M.mem α γ → ∃ β B T, M.mem β γ ∧ M.MemberSubset α β ∧
        Entry_d M β B F ∧ Entry_d M β T K ∧
        PreservedAt Z ω S R b B T (fun p => M.mem p B ∧ U p) := by
  constructor
  · intro final α ha
    obtain_dep ⟨B, T, hb, ht⟩ := prefix_rows Z sys hd ha
    exact ⟨α, B, T, ha, fun _ h => h, hb, ht, preserved_prefix Z sys ord hd hv gen ha hb ht final⟩
  intro cofinal
  have st := sys.stages γ D V hd hv
  obtain_dep ⟨p, hp⟩ := gen.inhabited
  have base := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l st.order zf gen base
  obtain ⟨members, big, _⟩ := survive_iff.mp ground
  refine ⟨e, chk, survive_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (full S x).mp hx
    exact (subset_iff e inj full).mpr (members a ha)
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := (full R x).mp hx
    exact (infinite_iff e inj full).mpr (big a ha)
  intro X sub
  obtain_dep ⟨_, e', checks, _, _, early⟩ := read
  have eq : e' ω = e ω := by
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base ω
    exact qval_unique_l (checks ω s cs) (chk ω s cs)
  obtain_dep ⟨α, C, L, r, ha, hc, hl, _, nr, val⟩ := early X (eq.symm ▸ sub)
  obtain_dep ⟨β, B, T, hb, le, hB, hT, good⟩ := cofinal α ha
  have name := row_name_l (sys.links α β C L B T hc hl hB hT le) nr
  have link := sys.links β γ B T D V hB hT hd hv (ord.transitive.memberSubset hb)
  obtain_dep ⟨j, h⟩ := prefix_model Z (sys.stages β B T hB hT).order st.order link gen
  obtain_dep ⟨i, check, comm⟩ := prefix_checks Z h sys hB hT e chk
  obtain_dep ⟨Y, vy⟩ := name_value_l (R := T) (z := B) (U := fun p => M.mem p B ∧ U p) name
  have same := qval_unique_l (h.names Y r vy) val
  rw [← same, ← comm ω] at sub
  rw [← same, ← comm ω, ← comm S, ← comm R]
  have ok := (preserved_iff Z (sys.stages β B T hB hT).base i check).mp good
  exact (answered_iff j h.injective h.full).mpr
    ((survive_iff.mp ok).2.2 Y ((subset_iff j h.injective h.full).mp sub))

end InfinitaryCombinatorics.CountableSupport

import UniformSplit

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {α B R b D V N K m τ E : M.Domain}

/-- The forced quotient name has a single old value in the original
hull. Use the same interpretation of activity as the window lemmas. -/
theorem read_quotient (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K) {U} (gen : Generic_d M B R B U) (gm : U m)
    (e : M.Domain → (extension_l M zf B R B U).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) :
    ∃ q, M.mem q N ∧ Active M B D V U q ∧ Qval_d M B R B U τ (e q) := by
  obtain_dep ⟨Y, ky⟩ := name_value_l (R := R) (z := B) (U := U) quot.1
  obtain_dep ⟨x, val⟩ := name_value_l (R := R) (z := B) (U := U) name
  obtain_dep ⟨q, a, qd, qn, rest, ga, rfl⟩ := (row_quot_value_l zf row.order gen quot ky e chk x).mp
    ((qval_mem_forcing_l row.order zf gen val ky).mp ⟨m, gm, hit⟩)
  exact ⟨q, qn, (active_iff Z link gen qd (gen.proper a ga).1 rest).mpr ga, val⟩

/-- The checked request need not be dense and need not be in N.
A local solution in the hull for every generic through m suffices.
Use the upstream quotient schema and the maximum principle once. -/
theorem select_move_name (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (row : Row_stage_d M α B R b) (link : Row_link_d pairs α B R D V)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K)
    (solve : ∀ U, Generic_d M B R B U → U m →
      ∀ q, M.mem q N → Active M B D V U q →
        (∃ e : M.Domain → (extension_l M zf B R B U).Domain,
          (∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) ∧
          (∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) ∧ Function.Injective e ∧
          Qval_d M B R B U τ (e q)) →
        ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ M.mem r E) :
    ∃ σ ν η, Name_d M B σ ∧ Check_d M b V ν ∧ Check_d M b E η ∧
      Mem_force_d M B R B m σ K ∧ Mem_force_d M B R B m σ η ∧ Rel_force_d M B R B ν m σ τ := by
  obtain_dep ⟨ν, cv, nv, _⟩ := zf_check_l M zf row.base V
  obtain_dep ⟨η, ce, ne, _⟩ := zf_check_l M zf row.base E
  let ρ := row_dense_env_l K η ν τ
  have names : ∀ i, Name_d M B (ρ.bound i) :=
    Fin.cases name (Fin.cases nv (Fin.cases ne (fun _ => quot.1)))
  have nz : m ≠ B := fun h => KP.mem_irrefl_d kp B (h ▸ hit.1)
  have ex : Forces_d M B R B (.existsE row_dense_s.code.erase) ρ m := by
    apply forces_countable_l row.order zf enum onto (.existsE row_dense_s.code.erase)
      row_dense_s.code.closed ρ names hit.1 nz
    intro U gen gm ξ val
    have gb := gen.upward m b gm row.base (row.top m hit.1)
    obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf gen gb
    obtain_dep ⟨q, qn, active, tq⟩ := read_quotient Z row link quot name hit gen gm e chk
    obtain_dep ⟨r, rn, hr, rq, re⟩ := solve U gen gm q qn active ⟨e, chk, full, inj, tq⟩
    obtain_dep ⟨a, ha, rest⟩ := link.restrict r hr.1
    have ga := (active_iff Z link gen hr.1 ha rest).mp hr
    have kv : Qval_d M B R B U K (ξ.bound 3) := val 3
    have eq₀ : ξ.bound 0 = e q := qval_unique_l (val 0) tq
    have eq₁ : ξ.bound 1 = e V := qval_unique_l (val 1) (chk V ν cv)
    have eq₂ : ξ.bound 2 = e E := qval_unique_l (val 2) (chk E η ce)
    have edge := image_entry_iff_l e inj full (KP.exists_pair kp) (extension_ext_l row.order zf gen)
    rw [Formula.satisfies_exists_iff]
    refine ⟨e r, ?_⟩
    change Formula.satisfies (ξ.push (e r)) (.conj (.mem .newest (.bound 4))
      (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))))
    simp only [Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      entry_sat_l _ (extension_ext_l row.order zf gen)]
    change e r ∈ ξ.bound 3 ∧ e r ∈ ξ.bound 2 ∧ Entry_d _ (e r) (ξ.bound 0) (ξ.bound 1)
    rw [eq₀, eq₁, eq₂]
    exact ⟨(row_quot_value_l zf row.order gen quot kv e chk _).mpr ⟨r, a, hr.1, rn, rest, ga, rfl⟩,
      (image_member_l e inj full).mpr re, (edge r q V).mp rq⟩
  obtain_dep ⟨σ, ns, _, pick⟩ := maximum_l row.order Z row_dense_s ρ names
  obtain ⟨mem, rest⟩ := (forces_conj_l (.mem .newest (.bound 4))
    (.conj (.mem .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 2))) (ρ.push σ) m).mp
      ((pick m hit.1 nz).mp ex)
  obtain ⟨task, le⟩ := (forces_conj_l (.mem .newest (.bound 3))
    (entry_m .newest (.bound 1) (.bound 2)) (ρ.push σ) m).mp rest
  exact ⟨σ, ν, η, ns, cv, ce, (forces_mem_l Z.1 .newest (.bound 4) (ρ.push σ) m).mp mem,
    (forces_mem_l Z.1 .newest (.bound 3) (ρ.push σ) m).mp task,
    (force_entry_l Z.1 (ρ.push σ) m .newest (.bound 1) (.bound 2)).mp le⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

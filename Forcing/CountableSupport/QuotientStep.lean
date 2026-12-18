import QuotientSelection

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

variable {ω χ I N α B R b β C S D V m τ K x E : M.Domain}

/-- The second half of a quotient transition is independent of
whether the name came from the ordinary dense-set lemma or from
a special preservation request outside the hull. -/
theorem advance_selected
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M C S C)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (code : KPair_d M x m τ) (master : Mstr_d M B R B N m)
    (quot : Row_quot_d pairs α B b D N K)
    (choice : ∃ σ ν η, Name_d M B σ ∧ Check_d M b V ν ∧ Check_d M b E η ∧
      Mem_force_d M B R B m σ K ∧ Mem_force_d M B R B m σ η ∧ Rel_force_d M B R B ν m σ τ)
    (good : M.Domain → Prop)
    (pil : ∀ ρ K', Row_quot_d pairs α B b C N K' → Name_d M B ρ → Mem_force_d M B R B m ρ K' →
      ∃ s, M.mem s C ∧ M.IsRestrictionOf pairs m s α ∧ Mstr_d M C S C N s ∧
        Row_quot_lower_d pairs α B R b C S N ρ m s ∧ good s) :
    ∃ y s σ η, Row_pr_state_d pairs β C S b D N y ∧ Row_pr_move_d pairs α B R b D V N β S E x y ∧
      KPair_d M y s σ ∧ good s ∧ Check_d M b E η ∧ Mem_force_d M C S C s σ η := by
  obtain_dep ⟨σ,ν,η,ns,cv,ce,sk,task,le⟩ := choice
  obtain_dep ⟨hw, reg, _, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  obtain_dep ⟨ρ, K', f, F, nr, quot', proj, cf, app, rk, rel⟩ :=
    row_project_name_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row last quot ns sk
  obtain_dep ⟨s, sc, ms, master', low, extra⟩ := pil ρ K' quot' nr rk
  obtain_dep ⟨γ, gn⟩ := gname_exists_l zf (first.mem b row.base)
  have accept := row_quot_accept_l zf row.order L first nr sc ms quot' rk gn low
  obtain_dep ⟨K'', quot'', ns', sk'⟩ :=
    row_quot_transfer_l zf row L first sc ms proj cf quot ns nr sk rel gn accept
  obtain_dep ⟨y, cy⟩ := (pairs).total s σ
  have cut := row_cut_project_l zf hw reg.isLimitOrdinal hh model.2 sub elem bn ab row proj app low
  have ne := check_name_l M (check_range_l M zf) row.base ce
  have lifted := (row_mem_force_l zf row.order L first master.1 ns ne).mp task
  have final := (regular_mem_l L σ η).1 m s (first.mem m master.1)
    ⟨sc, master'.2.1, first.below s m sc ms⟩ lifted
  exact ⟨y, s, σ, η, ⟨s, σ, K'', cy, master', ns', quot'', sk'⟩,
    ⟨m, τ, s, σ, K, ν, η, code, cy, ms, ns, quot, cv, ce, sk, task, le, cut⟩,
    cy, extra, ce, final⟩

/-- Project the selected name and use the interval lemma with an
extra requirement on the new master. The request may be outside
the hull. Its checked membership is carried to the new prefix. -/
theorem advance_quotient (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hull : Hsub_d pairs ω χ I N) (bn : M.mem β N) (ab : M.MemberSubset α β)
    (row : Row_stage_d M α B R b) (L : Cond_order_d M C S C) (O : Cond_order_d M D V D)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (code : KPair_d M x m τ) (master : Mstr_d M B R B N m)
    (quot : Row_quot_d pairs α B b D N K) (name : Name_d M B τ)
    (hit : Mem_force_d M B R B m τ K)
    (solve : ∀ U, Generic_d M B R B U → U m →
      ∀ q, M.mem q N → Active M B D V U q →
        (∃ e : M.Domain → (extension_l M zf B R B U).Domain,
          (∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) ∧
          (∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) ∧ Function.Injective e ∧
          Qval_d M B R B U τ (e q)) →
        ∃ r, M.mem r N ∧ Active M B D V U r ∧ Entry_d M r q V ∧ M.mem r E)
    (good : M.Domain → Prop)
    (pil : ∀ ρ K', Row_quot_d pairs α B b C N K' → Name_d M B ρ → Mem_force_d M B R B m ρ K' →
      ∃ s, M.mem s C ∧ M.IsRestrictionOf pairs m s α ∧ Mstr_d M C S C N s ∧
        Row_quot_lower_d pairs α B R b C S N ρ m s ∧ good s) :
    ∃ y s σ η, Row_pr_state_d pairs β C S b D N y ∧ Row_pr_move_d pairs α B R b D V N β S E x y ∧
      KPair_d M y s σ ∧ good s ∧ Check_d M b E η ∧ Mem_force_d M C S C s σ η := by
  exact advance_selected Z hull bn ab row L first last code master quot
    (select_move_name Z enum onto row (row_link_comp_l zf O ab first last) quot name hit solve) good pil

end RowQuotient

end InfinitaryCombinatorics.CountableSupport

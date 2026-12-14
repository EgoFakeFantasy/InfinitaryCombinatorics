import PPointLift
import MillerSuccessor

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace PPoint

open YesMetaZFC.SetTheory.Internal

variable {ω D δ F K b : M.Domain}

/-- Blass–Shelah 4.6, simultaneously at all member rows of one hull.
X is chosen in the ground, before the index, the master, the generic
and the list in N[G]. The same N supports the proper iteration lemma. -/
theorem master_family {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (base : PBase_d pairs ω D)
    (rule : Row_rule_d pairs true ω φ ρ) (pr : Row_pr_rule_d pairs φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F K)
    {A V k} (small : M.CardinalLessOrEqual pairs A ω) (vd : M.mem V D) (hk : M.mem k ω) :
    ∃ χ H N X, Hsub_d pairs ω χ H N ∧ M.MemberSubset A N ∧
      M.mem ω N ∧ M.mem D N ∧ M.mem δ N ∧ M.mem F N ∧ M.mem K N ∧ M.mem b N ∧
      (∀ β, M.mem β N → Row_pil_stage_d pairs F K b N β) ∧
      M.mem X D ∧ M.MemberSubset X V ∧ (∀ x, M.mem x X → M.mem k x) ∧
      (∀ Y, M.mem Y N → M.mem Y D → TailSub_d M ω X Y) ∧
      ∀ i B R q, M.mem i N → Entry_d M i B F → Entry_d M i R K →
        Mstr_d M B R B N q → ∀ U, Generic_d M B R B U → U q →
        Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω D b B R U →
        let E := extension_l M zf B R B U
        ∀ (e : M.Domain → E.Domain),
          (∀ a s, Check_d M b a s → Qval_d M B R B U s (e a)) →
          ∀ L, Ng_mem_d M B R B U N L →
            Levels E (e ω) (e D) L → Diagonal_d E (e ω) (e D) L (e X) := by
  obtain_dep ⟨t, J, graph, dt⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b D
  obtain_dep ⟨s, cs⟩ := check_exists_l M Z.1 (check_ind_l M zf) (check_ops_l M zf) b ω
  obtain_dep ⟨A₁, h₁⟩ := KP.exists_insert kp A D
  obtain_dep ⟨A₂, h₂⟩ := KP.exists_insert kp A₁ J
  obtain_dep ⟨A₃, h₃⟩ := KP.exists_insert kp A₂ t
  obtain_dep ⟨A₄, h₄⟩ := KP.exists_insert kp A₃ s
  have size := ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw
    (ZF.countable_insert_l pairs zf hw (ZF.countable_insert_l pairs zf hw small h₁) h₂) h₃) h₄
  obtain_dep ⟨W, χ, H, N, w, v, _, family, hull, inc, wn, fn, kn, len, bn, aux, _, lift, _⟩ :=
    row_iteration_pr_prepare_l Z hw rule pr it size
  have inc₃ a h := inc a ((h₄ a).mpr (Or.inl h))
  have inc₂ a h := inc₃ a ((h₃ a).mpr (Or.inl h))
  have inc₁ a h := inc₂ a ((h₂ a).mpr (Or.inl h))
  have dn := inc₁ D ((h₁ D).mpr (Or.inr rfl))
  have jn := inc₂ J ((h₂ J).mpr (Or.inr rfl))
  have tn := inc₃ t ((h₃ t).mpr (Or.inr rfl))
  have sn := inc s ((h₄ s).mpr (Or.inr rfl))
  have pil := row_pr_induction_l Z rule it family hull lift fn kn aux wn
  obtain_dep ⟨C, cap⟩ := KP.intersection_exists_d kp N D
  obtain_dep ⟨f, hf⟩ := hull.2.2.2.2.1
  obtain_dep ⟨g, hg⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset C N from fun Y hy => ((cap Y).mp hy).1)
  obtain_dep ⟨B, bd, tails⟩ := base.2.2.2 C (fun Y hy => ((cap Y).mp hy).2)
    (ZF.exists_compositionInjection zf pairs hg hf)
  obtain_dep ⟨X, xd, xb, xv, late⟩ := base.2.2.1 B bd V vd k hk
  have lower Y (yn : M.mem Y N) (yd : M.mem Y D) : TailSub_d M ω X Y := by
    obtain_dep ⟨a, ha, tail⟩ := tails Y ((cap Y).mpr ⟨yn, yd⟩)
    exact ⟨a, ha, fun z hz => tail z (xb z hz)⟩
  refine ⟨χ, H, N, X, hull, fun a h => inc₁ a ((h₁ a).mpr (.inl h)), wn, dn, len, fn, kn, bn,
    pil, xd, xv, late, lower, ?_⟩
  intro i P R q hin hp hr master U gen gq kept E e chk L name seq
  have row := it.1.stages i P R hp hr
  have gb := gen.upward q b gq row.base (row.top q master.1)
  obtain_dep ⟨j, cj, full, inj⟩ := check_map_l row.order zf gen gb
  obtain_dep ⟨ez, l, cl, good⟩ := kept
  have unique (u : M.Domain → E.Domain)
      (check : ∀ a s, Check_d M b a s → Qval_d M P R P U s (u a)) : u = e := by
    funext a
    obtain_dep ⟨r, cr, _⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (check a r cr) (chk a r cr)
  rw [unique j cj] at full inj
  rw [unique l cl] at good
  exact master_diagonal Z it.1 hull lift fn kn dn jn tn sn graph dt cs lower xd
    hin hp hr master gen gq ez e chk full inj good name seq

end PPoint

end InfinitaryCombinatorics.CountableSupport

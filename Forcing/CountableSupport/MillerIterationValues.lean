import CheckedIteration
import CHPPoint
import MillerLimits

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

namespace Miller

/-- For a P-point base only the decision of new subsets is needed at
a countable limit. Covering supplies the new countable lower bounds. -/
def DecisionsAtLimits (ω X b F K γ : M.Domain) : Prop :=
  ∀ i B R, Entry_d M i B F → Entry_d M i R K → M.mem i γ → M.IsCofinality pairs ω i →
    ∀ G, Generic_d M B R B G →
    Before Z (fun _ C => PBase_d (pairing C)) ω X b F K G i →
    let E := extension_l M zf B R B G
    ∀ e : M.Domain → E.Domain, (∀ a s, Check_d M b a s → Qval_d M B R B G s (e a)) →
      ∀ Y, E.MemberSubset Y (e ω) → ∃ A, E.mem A (e X) ∧ MonoSet_d E Y A

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

theorem pbase_of_limit_decisions (hw : M.IsOmega ω) (it : iter)
    (large : ¬ M.IsCofinality pairs ω γ) (base : PBase_d pairs ω R)
    (decisions : DecisionsAtLimits Z ω R b F K γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => PBase_d (pairing C)) ω R b D V U := by
  apply pbase_iteration Z hw it base _ hd hv gen
  rintro i B T hb ht ⟨le, cf⟩ G g ih
  have hi := le.resolve_left (fun eq => large (eq ▸ cf))
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  have row := it.1.stages i B T hb ht
  have proper := row_iteration_proper_l Z hw rule pr it i B T hb ht
  obtain_dep ⟨p, gp⟩ := g.inhabited
  have gb := g.upward p b gp row.base (row.top p (g.proper p gp).1)
  have ez := preserves_zfc_l row.order Z g
  obtain_dep ⟨e, chk, full, inj⟩ := check_map_l row.order zf g gb
  exact ⟨ez, e, chk, pbase_of_decisions Z hw base row.order proper g gb ez e chk full inj
    (decisions i B T hb ht hi cf G g ih e chk)⟩

/-- Conditional long-model calculation. Both remaining premises address
only countable-cofinality strict cuts, and each may use the induction
hypothesis for all smaller rows. CH constructs the ground witnesses. -/
theorem values_of_countable_steps {κ P} (hw : M.IsOmega ω)
    (one : M.IsHartogsNumber pairs κ ω) (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    (it : iter) (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (split : LimitStep Z (fun N _ => OmegaSplit_d N) ω P b F K
      (fun i => M.mem i γ ∧ M.IsCofinality pairs ω i))
    (decide : ∀ X, M.MemberSubset X P → PBase_d pairs ω X → DecisionsAtLimits Z ω X b F K γ) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := pairing ez
      (later).IsHartogsNumber I (e κ) (e ω) ∧ (later).IsHartogsNumber I (e γ) (e κ) ∧
      (later).IsRegularCardinal I (e γ) ∧
      LeastSize I (e κ) (UnboundedFamily I (e ω)) ∧
      LeastSize I (e κ) (SplittingFamily (later) (e ω)) ∧
      LeastSize I (e γ) (DominatingFamily I (e ω)) ∧
      LeastSize I (e κ) (ReapingFamily (later) (e ω)) ∧
      ∃ Q, (later).IsPowerSetOf Q (e ω) ∧ (later).IsCardinalOf I (e γ) Q := by
  obtain_dep ⟨ez, e, chk, full, inj, nat, first, second, reg, dom, cont⟩ :=
    omega_two Z hw one two power ch it hd hv gen
  obtain ⟨wk, kg, _, _, regγ⟩ := successor_facts Z hw one two
  have large : ¬ M.IsCofinality pairs ω γ := fun cf =>
    KP.mem_irrefl_d kp γ ((cf.eq regγ) ▸ two.1.transitive κ kg ω wk)
  obtain_dep ⟨X, sub, base⟩ := PPoint.of_ch Z hw one power ch
  obtain_dep ⟨_, j, cj, kept⟩ := pbase_of_limit_decisions Z hw it large base
    (decide X sub base) hd hv gen
  obtain_dep ⟨_, i, ci, rows⟩ := omega_split_iteration Z hw it (omega_split_power Z hw power)
    (fun a B T hb ht h => split a B T hb ht
      ⟨h.1.resolve_left (fun eq => large (eq ▸ h.2)), h.2⟩) hd hv gen
  have unique (k : M.Domain → (later).Domain)
      (check : ∀ a s, Check_d M b a s → Qval_d M D V D U s (k a)) : k = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf (it.1.stages γ D V hd hv).base a
    exact qval_unique_l (check a s cs) (chk a s cs)
  rw [unique j cj] at kept
  rw [unique i ci] at rows
  obtain_dep ⟨g, hg⟩ := ch.2.symm zf pairs
  have cap : (later).CardinalLessOrEqual (pairing ez) (e P) (e κ) :=
    ⟨e g, image_injection_l e inj full hg.1⟩
  obtain_dep ⟨h, hh⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨k, hk⟩ := ZF.exists_compositionInjection zf pairs hh hg.1
  have size : (later).CardinalLessOrEqual (pairing ez) (e X) (e κ) :=
    ⟨e k, image_injection_l e inj full hk⟩
  obtain ⟨ub, sp, rp⟩ := small_bsr ez nat first cap (OmegaSplit_d.splitting ez rows)
    size (PBase_d.reaping ez nat kept)
  exact ⟨ez, e, chk, full, inj, nat, first, second, reg, ub, sp, dom, rp, cont⟩

end Miller

end InfinitaryCombinatorics.CountableSupport

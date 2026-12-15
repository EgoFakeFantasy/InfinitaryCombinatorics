import BaseRequests

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A b δ F T γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- The stable side can have either colour. A counterexample in one
generic forces a counterexample in the generic constructed by fusion. -/
theorem decisions_of_serial {n} {φ : BinarySchema (n+4)} {ρ : Env M n}
    (hw : M.IsOmega ω) (rule : Row_rule_d pairs true ω φ ρ)
    (it : Row_iteration_d pairs true ω b φ ρ δ F T)
    (lim : M.IsLimitOrdinal γ) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (family : ∀ X, M.mem X A → M.MemberSubset X ω)
    (step : BaseSteps Z ω A b F T γ D V)
    (gen : Generic_d M D V D U) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (Y : (later).Domain) (sub : (later).MemberSubset Y (e ω)) :
    ∃ X, X ∈ e A ∧ MonoSet_d (later) Y X := by
  apply Classical.byContradiction
  intro no
  have fail : Undecided_d (later) (e ω) (e A) Y := ⟨sub, fun X h ok => no ⟨X, h, ok⟩⟩
  have row := it.1.stages γ D V hd hv
  obtain_dep ⟨p, t, hp, _, forced⟩ := force_obstruction Z
    (undecided_m (.bound 2) (.bound 1) .newest) (undecided_m_freeClosed _ _ _ rfl rfl rfl)
    Undecided_d (fun L _ η => undecided_sat_l L η (.bound 2) (.bound 1) .newest)
    row gen e chk fail
  obtain_dep ⟨H, K, bits, table⟩ := name_bits Z row.order ω b t
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o b
    (fun x => ⟨fun hx => (empty x hx).elim, fun hx => (it.1.empty x hx).elim⟩)
  have start := hw.subset_limitOrdinal kp lim b (eq ▸ ho)
  obtain_dep ⟨q, α, hq, qp, ha, side⟩ := stabilize Z hw it.1 hd hv start bits hp A
  have realize := fun {H K} (bits : Bits M ω D V H K) =>
    realize_bits Z hw rule it lim hd hv enum onto step bits hq ha
  rcases side with yes | neg
  · obtain_dep ⟨G, X, g, gq, xa, hit⟩ := realize bits yes
    obtain_dep ⟨f, L, cf, full, _, val, _, bad⟩ := forced G g (g.upward q p gq hp qp)
    have read := table G g (g.upward q b gq row.base (row.top q hq)) f cf L val
    apply bad (f X) ((full A _).mpr ⟨X, xa, rfl⟩)
    left
    intro z hz
    obtain ⟨i, ix, rfl⟩ := (full X z).mp hz
    have hi := family X xa i ix
    exact (read i hi).1.mpr (hit i hi ix)
  obtain_dep ⟨G, X, g, gq, xa, hit⟩ := realize bits.flip neg
  obtain_dep ⟨f, L, cf, full, _, val, _, bad⟩ := forced G g (g.upward q p gq hp qp)
  have read := table G g (g.upward q b gq row.base (row.top q hq)) f cf L val
  apply bad (f X) ((full A _).mpr ⟨X, xa, rfl⟩)
  right
  intro z hz
  obtain ⟨i, ix, rfl⟩ := (full X z).mp hz
  have hi := family X xa i ix
  exact (read i hi).2.mpr (hit i hi ix)
end RowQuotient

end InfinitaryCombinatorics.CountableSupport

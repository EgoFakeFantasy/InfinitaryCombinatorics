import InfinitaryCombinatorics.InnerModel.Spectrum.CardinalBound

/-! # Coding the accumulation points by labels

Adjoin one upper bound κ to the distinct labels. Assign a limit the
first element of this augmented range at or above it. Distinct limits
have a label strictly between them, so they have different codes.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

set_predicate Marker / marker_m (Q μ r) in M :=
  ⟪r ∈ Q ∧ μ ⊆ r ∧ ∀ s ∈ Q, μ ⊆ s → r ⊆ s⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Mark / mark_m (a Q z t τ p) in M using I :=
  ⟪(Factor(a,τ) ∧ OrderedPairConvention.Interpretation.satisfies_code_iff(p,z,τ)) ∨
    ∃ μ r, Accumulates(a,μ) ∧ hartogs_sat_l(τ,μ) ∧ Marker(Q,μ,r) ∧
      OrderedPairConvention.Interpretation.satisfies_code_iff(p,t,r)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a R Q μ ν r z t τ ρ p : M.Domain}

theoremₛ markerExists (ord : M.IsOrdinal κ) (lab : Labels I w κ X a)
    (ran : M.IsRangeOf I R a) (add : ∀ x, M.mem x Q ↔ M.mem x R ∨ x = κ)
    (acc : Accumulates I a μ) : ∃ r, Marker Q μ r := by
  obtain_dep ⟨T, ot, succ⟩ := KP.ordinal_successor_l K ord
  have kt := succ.predecessor_mem
  have qt : M.MemberSubset Q T := by
    intro x xq
    rcases (add x).mp xq with m | rfl
    · obtain_dep ⟨_, edge⟩ := (ran x).mp m
      exact ot.transitive κ kt x (lab.1.output_mem_of_pairMember edge)
    exact kt
  obtainₛ D, cut := ⟪s ∈ Q | μ ⊆ s⟫ via Z
  have kd := (cut κ).mpr ⟨(add κ).mpr (Or.inr rfl), limitSubset C ord lab acc⟩
  obtain_dep ⟨y, yd, first⟩ := ot.least_eq_l Z.1
    (fun i m => qt i ((cut i).mp m).1) ⟨κ, kd⟩
  obtain_dep ⟨yq, my⟩ := (cut y).mp yd
  refine ⟨y, yq, my, ?_⟩
  intro s sq ms
  rcases first s ((cut s).mpr ⟨sq, ms⟩) with eq | ys
  · exact eq ▸ fun _ h => h
  exact (ot.mem (qt s sq)).transitive y ys

theoremₛ markerSeparates (ran : M.IsRangeOf I R a) (sub : M.MemberSubset R Q)
    (acc : Accumulates I a ν) (lt : M.mem μ ν)
    (left : Marker Q μ r) (right : Marker Q ν r) : False := by
  obtain_dep ⟨i, s, is', ms, sn⟩ := acc.2.2 μ lt
  have sr := right.2.1 s sn
  have sub' := left.2.2 s (sub s ((ran s).mpr ⟨i, is'⟩)) ((acc.1.mem sn).transitive μ ms)
  exact KP.mem_irrefl_d K s (sub' s sr)

theoremₛ injectiveMark (ran : M.IsRangeOf I R a) (sub : M.MemberSubset R Q)
    (ne : z ≠ t) (m : Mark I a Q z t τ p) (n : Mark I a Q z t ρ p) : τ = ρ := by
  rcases m with ⟨_, e⟩ | ⟨u, i, au, tu, ui, e⟩ <;>
    rcases n with ⟨_, h⟩ | ⟨v, j, av, rv, vj, h⟩
  · exact (I.injective e h).2
  · exact (ne (I.injective e h).1).elim
  · exact (ne (I.injective h e).1).elim
  obtain rfl := (I.injective e h).2
  rcases KP.ordinal_trichotomy_l K au.1 av.1 with eq | uv | vu
  · subst v
    apply Z.1.eq_of_same_members
    intro x
    exact ⟨fun m => (rv.2 _ (tu.1.mem m)).mpr ((tu.2 _ (tu.1.mem m)).mp m),
      fun m => (tu.2 _ (rv.1.mem m)).mpr ((rv.2 _ (rv.1.mem m)).mp m)⟩
  · exact (markerSeparates C ran sub av uv ui vj).elim
  exact (markerSeparates C ran sub au vu vj ui).elim

end InfinitaryCombinatorics.DoddJensen.Spectrum

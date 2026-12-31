import MadPreservation
import MillerTraceSeed

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

open Mad RowQuotient
variable {ω A b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K
local_alias "later" => extension_l M zf D V D U

/-- A factor that can meet the projected trace requests of a lifted
hull preserves diagonalization at every stage of its proper iteration. -/
theorem one_hit_all_for {θ : UnarySchema 2}
    (spec : Definable.Ordered.{u} θ) (proper : Definable.IsProper.{u} θ)
    (guide : Guides.{u} θ) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema θ)) ρ δ F K) (fam : OneHit_d pairs ω A)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => OneHit_d (pairing C)) ω A b D V U := by
  by_cases h : ∃ i, M.mem i γ
  · have ord := it.1.conditions.1.mem ((it.1.conditions.2.2 γ).mpr ⟨D, hd⟩)
    have bg := ord.empty_mem_of_nonempty kp h it.1.empty
    obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z θ proper ρ)
    exact one_hit_of_trace Z enum onto hw fam rule pr it bg hd hv
      (trace_seed_for Z spec guide enum onto hw it hd hv) gen
  exact checked_zero Z _ (oneHit_m (.bound 1) .newest)
    (fun _ C η => oneHit_sat_l (pairing C) C.1 η (.bound 1) .newest)
    (fun i hi => h ⟨i, hi⟩) (it.1.stages γ D V hd hv) gen fam

/-- The one-member diagonalization property survives all rows of
the countable-support Miller iteration. No CH assumption is needed
for preservation, and no bound is placed on the iteration length. -/
theorem one_hit_all (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : iter) (fam : OneHit_d pairs ω A)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => OneHit_d (pairing C)) ω A b D V U :=
  one_hit_all_for Z ordered presentation.projections miller_guides enum onto hw it fam hd hv gen

/-- For the given checked embedding, the same family is still MAD and
still meets positive rows, including rows new to the extension. -/
theorem mad_all (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (it : iter) (mad : MadFamily_d pairs ω A) (hit : OneHit_d pairs ω A)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e) :
    MadFamily_d (pairing ez) (e ω) (e A) ∧ OneHit_d (pairing ez) (e ω) (e A) := by
  have st := it.1.stages γ D V hd hv
  obtain_dep ⟨_, j, cj, good⟩ := one_hit_all Z enum onto hw it hit hd hv gen
  have unique : j = e := by
    funext a
    obtain_dep ⟨s, cs, _⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (cj a s cs) (chk a s cs)
  subst j
  have nat := image_omega_l (hEN := ez.1) e inj full zf
    (internal_foundation_l st.order zf gen) hw
    (fun C => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) C (e ω))
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨f, hf⟩ := mad.1
  refine ⟨⟨⟨e f, image_injection_l e inj full hf⟩, ?_, ?_,
    fun X big => maximal_of_one_hit ez nat good big⟩, good⟩
  · intro a ha
    obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
    exact (infinite_iff e inj full).mpr (mad.2.1 x hx)
  intro a ha b' hb overlap
  obtain_dep ⟨x, hx, rfl⟩ := (full A a).mp ha
  obtain_dep ⟨y, hy, rfl⟩ := (full A b').mp hb
  apply congrArg e
  apply mad.2.2.1 x hx y hy
  intro n hn
  obtain_dep ⟨i, ix, iy, ni⟩ := overlap (e n) (mem.mpr hn)
  obtain_dep ⟨t, tx, rfl⟩ := (full x i).mp ix
  exact ⟨t, tx, mem.mp iy, mem.mp ni⟩

end Miller

end InfinitaryCombinatorics.CountableSupport

import WeakIteration
import RequestDensity

/-! The preservation law in the original sentence calculus, and its use in any universe. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WeakBounding
open YesMetaZFC.SetTheory.Combinatorics
variable {w X N b B R D V F K H G L p f g k n δ γ α : M.Domain}
variable (I : kpair_convention_l.Interpretation M) in
set_predicate DirectedFamily_d / directedFamily_m (w X) in M using I :=
  ⟪∀ A, A ⊆ X → Formula.satisfies_cardinalLessOrEqual_iff(A,w) →
    ∃ g ∈ X, ∀ x ∈ A, Values.eventually_sat_l(w,x,g)⟫

variable (I : kpair_convention_l.Interpretation M) (hist : BinarySchema 3) in
set_predicate Forced_d / forced_m () bound in M using I, hist :=
  ⟪∀ ω W b δ F K i D V w x, Formula.satisfies_isOmega_iff(ω) → Values.unbFamily_sat_l(ω,W) →
    directedFamily_sat_l(ω,W) →
    binary_pred_anchor_l(rowₛ[δ,b,ω],F,K,ω) → entry_sat_l(i,D,F) → entry_sat_l(i,V,K) →
    check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨Values.unbFamily_m (.bound 1) .newest,
      Values.unbFamily_m_freeClosed _ _ rfl rfl⟩]
      (rowₛ[x,w],D,V,D)⟫

variable (θ : UnarySchema 2)

/-- Every countably directed unbounded family remains unbounded
in every row of the finite support iteration. -/
noncomputable def forced : Sentence :=
  ⟨forced_m (Definable.history θ false),forced_m_freeClosed _⟩

theoremₛ derives (spec : Definable.IsCCC.{0} θ) (step : Step.{0} θ) :
    Derives ZFC (forced θ) := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (forced_sat_l (pairing C) (Definable.history θ false) C.1 η).mpr
  intro ω W b δ F K i D V w x hw ub directed hist hd hv cw cx p hp nz
  have it := (Definable.history_iff C θ false ω δ b F K).mp hist
  have row := it.1.stages i D V hd hv
  have z := ZFC.models_zf_l C
  have nw := check_name_l N (check_range_l N z) row.base cw
  have nx := check_name_l N (check_range_l N z) row.base cx
  apply forces_countable_l row.order z enum onto formula closed
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env N 2)
    (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro G gen _ ξ val
  obtain_dep ⟨ez,e,chk,good⟩ := iteration C θ spec step hw ub directed it hd hv gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ex : ξ.bound 0 = e W := qval_unique_l (val 0) (chk W x cx)
  apply (read _ ez ξ).mpr
  rw [ew,ex]
  exact good

/-- Apply the derived sentence over an arbitrary ground structure in
any universe. The enumeration used by the proof of derivability has
disappeared. -/
theoremₛ preserves (proof : Derives ZFC (forced θ))
    {ω W i} {U : M.Domain → Prop} (hw : M.IsOmega ω)
    (ub : UnboundedFamily pairs ω W) (directed : Directed pairs ω W)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    UnboundedAt Z ω W b D V U := by
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  have gb := gen.upward p b gp row.base (row.top p hp.1)
  obtain_dep ⟨w,cw,_⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨x,cx,_⟩ := zf_check_l M zf row.base W
  have sat := FirstOrderSemantics.sound_l Z proof
  rw [Structure.satisfiesSentence_iff] at sat
  have force := (forced_sat_l pairs (Definable.history θ false) Z.1 (Definable.nilEnv ω)).mp
    (sat (fun _ => ω)) ω W b δ F K i D V w x hw ub directed
    ((Definable.history_iff Z θ false ω δ b F K).mpr it) hd hv cw cx p hp.1 hp.2
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  let Y := extension_l M zf D V D U
  let ξ : Env Y 2 := ((Definable.nilEnv (M := Y) (e ω)).push (e ω)).push (e W)
  have truth := (forcing_closed_truth_l zf row.order gen formula closed
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env M 2) ξ
    (Fin.cases (chk W x cx) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i)))).mp ⟨p,gp,force⟩
  exact ⟨ez,e,chk,(read _ ez ξ).mp truth⟩

end WeakBounding


end InfinitaryCombinatorics.CountableSupport

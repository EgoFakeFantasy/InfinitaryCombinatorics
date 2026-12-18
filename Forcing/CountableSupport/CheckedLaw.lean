import WeakIteration

/-! Generic object-level transfer for two checked parameters in support iterations. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CheckedLaw
variable {w X b D V F K δ γ : M.Domain}
variable (θ : UnarySchema 2) (ψ : BinarySchema 0)

section
variable (cs : Bool)

section
variable (χ : BinarySchema 0)

/- The formula defining the ground tests need not agree with the
property of their images. In particular the ground reals are no
longer all the reals after a real-adding step. -/
variable (M : Structure.{u}) in
set_predicate Between_d / between_m () bound in M :=
  ⟪∀ ω W b δ F K i D V w x, Formula.satisfies_isOmega_iff(ω) →
    binary_pred_anchor_l[χ] (rowₛ[],ω,W,ω) →
    binary_pred_anchor_l[Definable.history θ cs] (rowₛ[δ,b,ω],F,K,ω) →
    entry_sat_l(i,D,F) → entry_sat_l(i,V,K) →
    check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[x,w],D,V,D)⟫

noncomputable def between : Sentence :=
  ⟨between_m θ ψ cs χ,between_m_freeClosed _ _ _ _⟩

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ P N C (η.bound 1) (η.bound 0))

variable (R : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (input : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η χ.code.erase ↔ R N C (η.bound 1) (η.bound 0))

def Transfer : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) (enum : Nat → N.Domain), Function.Surjective enum →
    ∀ {w X b δ F K i D V : N.Domain} {G : N.Domain → Prop},
    N.IsOmega w → R N C w X →
    Row_iteration_d (pairing C) cs w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K →
    Entry_d N i D F → Entry_d N i V K → Generic_d N D V D G →
    Miller.CheckedAt C P w X b D V G

/-- Turn a preservation proof for two checked parameters into the
object sentence asserting forcing at every internal stage. -/
theoremₛ derives_transfer (Q : ∀ N : Structure.{0}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{0}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ Q N C (η.bound 1) (η.bound 0))
    (A : ∀ N : Structure.{0}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (input : ∀ (N : Structure.{0}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η χ.code.erase ↔ A N C (η.bound 1) (η.bound 0))
    (iter : Transfer θ cs Q A) : Derives ZFC (between θ ψ cs χ) := by
  apply Values.derive_on_countable_grounds
  intro N C enum onto η
  apply (between_sat_l θ ψ cs χ N C.1 η).mpr
  intro ω W b δ F K i D V w x hw initial hist hd hv cw cx p hp nz
  have it := (Definable.history_iff C θ cs ω δ b F K).mp hist
  have row := it.1.stages i D V hd hv
  have z := ZFC.models_zf_l C
  have nw := check_name_l N (check_range_l N z) row.base cw
  have nx := check_name_l N (check_range_l N z) row.base cx
  apply forces_countable_l row.order z enum onto ψ.code.erase ψ.code.closed
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env N 2)
    (Fin.cases nx (Fin.cases nw (fun i => Fin.elim0 i))) hp nz
  intro G gen _ ξ val
  have test (ρ : Env N 0) : χ.denote ρ ω W ↔ A N C ω W :=
    (BinarySchema.denote_iff χ ρ ω W).trans (input _ C ((ρ.push ω).push W))
  obtain_dep ⟨ez,e,chk,good⟩ := iter N C enum onto hw ((test _).mp initial) it hd hv gen
  have ew : ξ.bound 1 = e ω := qval_unique_l (val 1) (chk ω w cw)
  have ex : ξ.bound 0 = e W := qval_unique_l (val 0) (chk W x cx)
  apply (read _ ez ξ).mpr
  rw [ew,ex]
  exact good

include read input in
/-- Apply the derived sentence over an arbitrary ground structure in
any universe. The enumeration used by the proof of derivability has
disappeared. -/
theoremₛ preserves_transfer (proof : Derives ZFC (between θ ψ cs χ))
    {ω W i} {U : M.Domain → Prop} (hw : M.IsOmega ω)
    (initial : R M Z ω W)
    (it : Row_iteration_d pairs cs ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z P ω W b D V U := by
  have row := it.1.stages i D V hd hv
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have hp := gen.proper p gp
  have gb := gen.upward p b gp row.base (row.top p hp.1)
  obtain_dep ⟨w,cw,_⟩ := zf_check_l M zf row.base ω
  obtain_dep ⟨x,cx,_⟩ := zf_check_l M zf row.base W
  have sat := FirstOrderSemantics.sound_l Z proof
  rw [Structure.satisfiesSentence_iff] at sat
  have test (ρ : Env M 0) : χ.denote ρ ω W ↔ R M Z ω W :=
    (BinarySchema.denote_iff χ ρ ω W).trans (input _ Z ((ρ.push ω).push W))
  have force := (between_sat_l θ ψ cs χ M Z.1 (Definable.nilEnv ω)).mp
    (sat (fun _ => ω)) ω W b δ F K i D V w x hw
    ((test _).mpr initial)
    ((Definable.history_iff Z θ cs ω δ b F K).mpr it) hd hv cw cx p hp.1 hp.2
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l row.order zf gen gb
  have ez := preserves_zfc_l row.order Z gen
  let Y := extension_l M zf D V D U
  let ξ : Env Y 2 := ((Definable.nilEnv (M := Y) (e ω)).push (e ω)).push (e W)
  have truth := (forcing_closed_truth_l zf row.order gen ψ.code.erase ψ.code.closed
    (⟨Surface.sp_cons x (Surface.sp_cons w Fin.elim0),fun _ => D⟩ : Env M 2) ξ
    (Fin.cases (chk W x cx) (Fin.cases (chk ω w cw) (fun i => Fin.elim0 i)))).mp ⟨p,gp,force⟩
  exact ⟨ez,e,chk,(read _ ez ξ).mp truth⟩

end

variable (M : Structure.{u}) in
set_predicate AtStages_d / atStages_m () bound in M :=
  ⟪∀ ω W b δ F K i D V w x, Formula.satisfies_isOmega_iff(ω) →
    binary_pred_anchor_l[ψ] (rowₛ[],ω,W,ω) →
    binary_pred_anchor_l[Definable.history θ cs] (rowₛ[δ,b,ω],F,K,ω) →
    entry_sat_l(i,D,F) → entry_sat_l(i,V,K) →
    check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[x,w],D,V,D)⟫

noncomputable def atStages : Sentence :=
  ⟨atStages_m θ ψ cs,atStages_m_freeClosed _ _ _⟩

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ P N C (η.bound 1) (η.bound 0))

def CountableGrounds : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) (enum : Nat → N.Domain), Function.Surjective enum →
    ∀ {w X b δ F K i D V : N.Domain} {G : N.Domain → Prop},
    N.IsOmega w → P N C w X →
    Row_iteration_d (pairing C) cs w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K →
    Entry_d N i D F → Entry_d N i V K → Generic_d N D V D G →
    Miller.CheckedAt C P w X b D V G

/-- Turn a preservation proof for two checked parameters into the
object sentence asserting forcing at every internal stage. -/
theoremₛ derives_support (Q : ∀ N : Structure.{0}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{0}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ Q N C (η.bound 1) (η.bound 0))
    (iter : CountableGrounds θ cs Q) : Derives ZFC (atStages θ ψ cs) :=
  derives_transfer θ ψ cs ψ Q read Q read iter

include read in
/-- Apply the derived sentence over an arbitrary ground structure in
any universe. The enumeration used by the proof of derivability has
disappeared. -/
theoremₛ preserves_support (proof : Derives ZFC (atStages θ ψ cs))
    {ω W i} {U : M.Domain → Prop} (hw : M.IsOmega ω)
    (initial : P M Z ω W)
    (it : Row_iteration_d pairs cs ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z P ω W b D V U :=
  preserves_transfer Z θ ψ cs ψ P read P read proof hw initial it hd hv gen

end

/- The finite support presentation keeps its original formula. -/
variable (M : Structure.{u}) in
set_predicate Forced_d / forced_m () bound in M :=
  ⟪∀ ω W b δ F K i D V w x, Formula.satisfies_isOmega_iff(ω) →
    binary_pred_anchor_l[ψ] (rowₛ[],ω,W,ω) →
    binary_pred_anchor_l[Definable.history θ false] (rowₛ[δ,b,ω],F,K,ω) →
    entry_sat_l(i,D,F) → entry_sat_l(i,V,K) →
    check_sat_l(b,ω,w) → check_sat_l(b,W,x) →
    force_all_anchor_sat_l[⟨ψ.code.erase,ψ.code.closed⟩] (rowₛ[x,w],D,V,D)⟫

noncomputable def forced : Sentence :=
  ⟨forced_m θ ψ,forced_m_freeClosed _ _⟩

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ P N C (η.bound 1) (η.bound 0))

def AllRows : Prop :=
  ∀ (N : Structure.{u}) (C : N.Models ZFC) {w X b δ F K i D V : N.Domain} {G : N.Domain → Prop},
    N.IsOmega w → P N C w X →
    Row_iteration_d (pairing C) false w b (successor (Definable.nameSchema θ))
      (Definable.nilEnv w) δ F K →
    Entry_d N i D F → Entry_d N i V K → Generic_d N D V D G →
    Miller.CheckedAt C P w X b D V G

/-- Turn a preservation proof for two checked parameters into the
object sentence asserting forcing at every internal stage. -/
theoremₛ derives (Q : ∀ N : Structure.{0}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (read : ∀ (N : Structure.{0}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η ψ.code.erase ↔ Q N C (η.bound 1) (η.bound 0))
    (iter : AllRows θ Q) : Derives ZFC (forced θ ψ) := by
  exact derives_support θ ψ false Q read (fun N C _ _ => iter N C)

include read in
/-- Apply the derived sentence over an arbitrary ground structure in
any universe. The enumeration used by the proof of derivability has
disappeared. -/
theoremₛ preserves (proof : Derives ZFC (forced θ ψ))
    {ω W i} {U : M.Domain → Prop} (hw : M.IsOmega ω)
    (initial : P M Z ω W)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema θ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M i D F) (hv : Entry_d M i V K) (gen : Generic_d M D V D U) :
    Miller.CheckedAt Z P ω W b D V U := by
  exact preserves_support Z θ ψ false P read proof hw initial it hd hv gen

end CheckedLaw

end InfinitaryCombinatorics.CountableSupport

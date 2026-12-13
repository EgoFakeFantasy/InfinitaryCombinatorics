import MaxChain

/-! Regular open subsets of the forcing preorder. A point outside a
regular open set has a refinement whose entire cone misses it. -/

namespace InfinitaryCombinatorics.Suslin

open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Pmax.Prep
universe u


section
variable (M : Structure.{u})

set_predicate Avoid[M] / avoid_m (Q S A x) in M :=
  ⟪∀ y ∈ Q, entry_sat_l(y, x, S) → ¬ (y ∈ A)⟫

set_predicate RegularCut[M] / regularCut_m (Q S A) in M :=
  ⟪Inc(A, Q) ∧ (∀ x ∈ A, ∀ y ∈ Q, entry_sat_l(y, x, S) → y ∈ A) ∧
    ∀ x ∈ Q, ¬ (x ∈ A) → ∃ y ∈ Q, entry_sat_l(y, x, S) ∧ Avoid(Q, S, A, y)⟫

set_predicate ClosurePoint[M] / closurePoint_m (Q S U x) in M :=
  ⟪∀ y ∈ Q, entry_sat_l(y, x, S) → ∃ z ∈ Q, entry_sat_l(z, y, S) ∧ z ∈ U⟫

set_predicate AddCone[M] / addCone_m (S A x t) in M :=
  ⟪t ∈ A ∨ entry_sat_l(t, x, S)⟫

set_predicate ProperCut[M] / properCut_m (Q A) in M :=
  ⟪(∃ x, x ∈ A) ∧ (∃ x ∈ Q, ¬ (x ∈ A))⟫

end

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kpair_interpretation_l M (And.left C) (KP.exists_pair K)
variable {ω κ P R H Q S X L A B D U V x y z : M.Domain}


theorem Inc.trans (ab : Inc M A B) (bd : Inc M B D) : Inc M A D :=
  fun t ht => bd t (ab t ht)

theorem incRefl (M : Structure.{u}) (A : M.Domain) : Inc M A A := fun _ h => h

def Strict (M : Structure.{u}) (A B : M.Domain) : Prop := Inc M A B ∧ ¬ Inc M B A

theorem Strict.witness (h : Strict M A B) : ∃ x, M.mem x B ∧ ¬ M.mem x A := by
  apply Classical.byContradiction
  exact fun no => h.2 (fun x hx => Classical.byContradiction fun n => no ⟨x, hx, n⟩)

theorem Strict.trans (h : Strict M A B) (g : Strict M B D) : Strict M A D :=
  ⟨h.1.trans g.1, fun da => h.2 (g.1.trans da)⟩

theorem RegularCut.force (reg : RegularCut M Q S A) (hx : M.mem x Q)
    (h : ClosurePoint M Q S A x) : M.mem x A := by
  apply Classical.byContradiction
  intro n
  obtain_dep ⟨y, hy, yx, avoid⟩ := reg.2.2 x hx n
  obtain_dep ⟨z, hz, zy, za⟩ := h y hy yx
  exact avoid z hz zy za

variable (O : Cond_order_d M Q S Q)
include C O in
theorem regularize (sub : Inc M U Q)
    (down : ∀ x, M.mem x U → ∀ y, M.mem y Q → Entry_d M y x S → M.mem y U) :
    ∃ A, RegularCut M Q S A ∧ Inc M U A ∧
      (∀ B, RegularCut M Q S B → Inc M U B → Inc M A B) ∧
      ∀ x, M.mem x Q → Avoid M Q S U x → Avoid M Q S A x := by
  let ρ : Env M 3 := ⟨fun i => [Q,S,U].get i, fun _ => Q⟩
  let φ : UnarySchema 3 := {
    code := closedₛ closurePoint_m (.bound 1) (.bound 2) (.bound 3) .newest }
  obtain ⟨A, h⟩ := ZF.separation_exists_d Z φ ρ Q
  have mem x : M.mem x A ↔ M.mem x Q ∧ ClosurePoint M Q S U x :=
    (h x).trans (and_congr_right fun _ => readₛ closurePoint_sat_l M C.1 ..)
  have miss x (hx : M.mem x Q) (av : Avoid M Q S U x) : Avoid M Q S A x := by
    intro y hy yx ya
    obtain_dep ⟨z, hz, zy, zu⟩ := ((mem y).mp ya).2 y hy (O.refl y hy)
    exact av z hz (O.trans z y x hz hy hx zy yx) zu
  refine ⟨A, ⟨fun x hx => ((mem x).mp hx).1, ?_, ?_⟩, ?_, ?_, miss⟩
  · intro x hx y hy yx
    obtain ⟨px, cp⟩ := (mem x).mp hx
    exact (mem y).mpr ⟨hy, fun z hz zy => cp z hz (O.trans z y x hz hy px zy yx)⟩
  · intro x hx n
    apply Classical.byContradiction
    intro no
    apply n
    refine (mem x).mpr ⟨hx, fun y hy yx => Classical.byContradiction fun none => ?_⟩
    exact no ⟨y, hy, yx, miss y hy (fun z hz zy zu => none ⟨z, hz, zy, zu⟩)⟩
  · exact fun x hx => (mem x).mpr ⟨sub x hx, fun y hy yx =>
      ⟨y, hy, O.refl y hy, down x hx y hy yx⟩⟩
  intro B reg ub x hx
  obtain ⟨px, cp⟩ := (mem x).mp hx
  refine reg.force px (fun y hy yx => ?_)
  obtain_dep ⟨z, hz, zy, zu⟩ := cp y hy yx
  exact ⟨z, hz, zy, ub z zu⟩

def Atomless (M : Structure.{u}) (Q S : M.Domain) : Prop :=
  ∀ p, M.mem p Q → ∃ x y, M.mem x Q ∧ M.mem y Q ∧ Entry_d M x p S ∧
    Entry_d M y p S ∧ ¬ Cmp_d M Q S Q x y

include C O in
theorem splitCut (atom : Atomless M Q S)
    (ra : RegularCut M Q S A) (rb : RegularCut M Q S B) (lt : Strict M A B) :
    ∃ D, RegularCut M Q S D ∧ Strict M A D ∧ Strict M D B := by
  obtain_dep ⟨t, tb, ta⟩ := lt.witness
  obtain_dep ⟨p, hp, pt, miss⟩ := ra.2.2 t (rb.1 t tb) ta
  obtain_dep ⟨x, y, hx, hy, xp, yp, dis⟩ := atom p hp
  have pb := rb.2.1 t tb p hp pt
  have xb := rb.2.1 p pb x hx xp
  have yb := rb.2.1 p pb y hy yp
  let ρ : Env M 3 := ⟨fun i => [S,A,x].get i, fun _ => S⟩
  let φ : UnarySchema 3 := {
    code := closedₛ addCone_m (.bound 1) (.bound 2) (.bound 3) .newest }
  obtain ⟨U, h⟩ := ZF.separation_exists_d Z φ ρ Q
  have mem z : M.mem z U ↔ M.mem z Q ∧ AddCone M S A x z :=
    (h z).trans (and_congr_right fun _ => readₛ addCone_sat_l M C.1 ..)
  have down z (zu : M.mem z U) w (hw : M.mem w Q) (wz : Entry_d M w z S) : M.mem w U := by
    obtain ⟨hz, h⟩ := (mem z).mp zu
    exact (mem w).mpr ⟨hw, h.imp (fun za => ra.2.1 z za w hw wz) (O.trans w z x hw hz hx wz)⟩
  obtain_dep ⟨D, rd, ud, least, keep⟩ := regularize C O (U := U) (fun z hz => ((mem z).mp hz).1) down
  have av : Avoid M Q S U y := by
    intro z hz zy zu
    exact ((mem z).mp zu).2.elim (miss z hz (O.trans z y p hz hy hp zy yp))
      (fun zx => dis ⟨z, ⟨hz, ne_of_mem C hz, zx⟩, zy⟩)
  refine ⟨D, rd, ⟨fun z za => ud z ((mem z).mpr ⟨ra.1 z za, Or.inl za⟩), fun da => ?_⟩,
    least B rb ?_, fun bd => keep y hy av y hy (O.refl y hy) (bd y yb)⟩
  · exact miss x hx xp (da x (ud x ((mem x).mpr ⟨hx, Or.inr (O.refl x hx)⟩)))
  intro z zu
  obtain ⟨hz, h⟩ := (mem z).mp zu
  exact h.elim (lt.1 z) (rb.2.1 x xb z hz)

end InfinitaryCombinatorics.Suslin

import Formalizations.CHBracket.CertificateTruth

/-!
# Recovering every instance of separation and collection
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

namespace Axiomatization
open InternalPower
open CountableModels

namespace Certificate
variable {S : Structure.{1}} (C : Certificate S) {n : ℕ}

theorem unary (p : UnarySchema n) (ρ : Env C.M n) :
    ∃ A, S.mem A C.D ∧ ∀ x : C.T, S.mem x.val A ↔ p.denote ρ x := by
  have h : C.Coded (id : C.T → C.T) (fun x => ρ.push x) := by
    refine ⟨fun j => ?_,fun j => const _ (ρ.free j)⟩
    cases j using Fin.cases with
    | zero => exact identity _
    | succ j => exact const _ (ρ.bound j)
  obtain ⟨A,m,t⟩ := C.represents p.code.erase h
  exact ⟨_,m,fun x => (t x).trans (p.denote_iff ρ x).symm⟩

theorem binary (p : BinarySchema n) (ρ : Env C.M n) :
    ∃ A, S.mem A C.D ∧ ∀ x y : C.T, Link_d S A y.val x.val ↔ p.denote ρ x y := by
  have h : C.Coded (id : C.T → C.T) (fun x => ρ.push x) := by
    refine ⟨fun j => ?_,fun j => const _ (ρ.free j)⟩
    cases j using Fin.cases with
    | zero => exact identity _
    | succ j => exact const _ (ρ.bound j)
  obtain ⟨A,m,t⟩ := C.represents p.code.erase h.push
  exact ⟨_,m,fun x y => (C.edge A y x).trans
    ((t (y,x)).trans (p.denote_iff ρ x y).symm)⟩

theorem separation : Sep_schema_d C.M := by
  intro n p ρ x
  obtain ⟨P,u,t⟩ := C.unary p ρ
  obtain ⟨B,h,k⟩ := C.instances.1 P u _ x.property
  exact ⟨⟨_,h⟩,fun z => (k z.val).trans (and_congr_right' (t z))⟩

theorem collection (p : BinarySchema n) (ρ : Env C.M n) (x : C.T)
    (h : ∀ a : C.T, S.mem a.val x.val → ∃ b, p.denote ρ a b) :
    ∃ B : C.T, ∀ a : C.T, S.mem a.val x.val → ∃ b : C.T, S.mem b.val B.val ∧ p.denote ρ a b := by
  obtain ⟨P,u,t⟩ := C.binary p ρ
  have a : ∀ z, S.mem z x.val → ∃ y, S.mem y C.U ∧ Link_d S P y z := by
    intro z m
    let w : C.T := ⟨_,C.trans _ x.property _ m⟩
    obtain ⟨y,r⟩ := h w m
    exact ⟨_,y.property,(t w y).mpr r⟩
  obtain ⟨B,k,l⟩ := C.instances.2 _ u _ x.property a
  refine ⟨⟨_,k⟩,fun z m => ?_⟩
  obtain ⟨y,r,q⟩ := l _ m
  exact ⟨⟨_,C.trans _ k _ r⟩,r,(t z _).mp q⟩

theorem separates (p : UnarySchema n) : C.M.SatisfiesSentence (Axioms.Schema.separation p) := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (Formula.satisfies_forallClosure_iff _ _).mpr
  intro b
  exact (Axioms.Schema.separation_sat_iff_d ⟨b,f⟩ p).mpr (C.separation p _)

theorem collects (p : BinarySchema n) : C.M.SatisfiesSentence (Axioms.Schema.collection p) := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (Formula.satisfies_forallClosure_iff _ _).mpr
  intro b
  exact (Axioms.Schema.collection_sat_iff_d ⟨b,f⟩ p).mpr (C.collection p _)

end Certificate
end Axiomatization
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

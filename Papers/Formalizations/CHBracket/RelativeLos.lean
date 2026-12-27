import Formalizations.CHBracket.RelativeWitness

/-!
# Łoś's theorem for both sets of representatives

The target may be any surjective presentation with the right
membership relation. This first applies to the graphs themselves,
and then to the actual transitive collapse inside the ground.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

open YesMetaZFC.SetTheory.LargeCardinal YesMetaZFC.SetTheory.Internal

namespace Index
variable {W : Frame (S := S) κ} (P : Index W)
variable {n : ℕ}

theorem decides_truth (r : Fin n → P.Rep) (φ : Formula 0 n) (b : φ.FreeClosed) :
    P.Big (fun i => P.TrueAt r φ i = P.Big (P.TrueAt r φ)) := by
  by_cases h : P.Big (P.TrueAt r φ)
  · exact P.mono h fun _ _ t => propext (iff_of_true t h)
  exact P.mono ((P.truth_neg _ _ b).mpr h) fun _ _ t => propext (iff_of_false t h)

theorem binary (r : Fin n → P.Rep) (φ ψ : Formula 0 n) (a : φ.FreeClosed)
    (b : ψ.FreeClosed) (op : Prop → Prop → Prop) :
    op (P.Big (P.TrueAt r φ)) (P.Big (P.TrueAt r ψ)) ↔
      P.Big (fun i => op (P.TrueAt r φ i) (P.TrueAt r ψ i)) := by
  have k := P.both.mpr ⟨P.decides_truth r φ a,P.decides_truth r ψ b⟩
  constructor
  · intro h
    exact P.mono k fun _ _ t => by rw [t.1,t.2]; exact h
  intro q
  obtain ⟨i,_,⟨h,l⟩,m⟩ := P.point (P.both.mpr ⟨k,q⟩)
  rwa [h,l] at m

variable {Q : Structure.{1}} (F : P.Rep → Q.Domain)
    (onto : Function.Surjective F)
    (atom : ∀ f g, Q.mem (F f) (F g) ↔ Rd_entry_d (P.raw f) (P.raw g) P.rel)
include onto atom

theorem los_pure (φ : Formula 0 n) (b : φ.FreeClosed) (r : Fin n → P.Rep) (ρ : Env Q n)
    (h : ∀ j, ρ.bound j = F (r j)) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ P.Big (P.TrueAt r φ) := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at b
  case truth => exact ⟨fun _ => P.all (fun _ _ => True.intro),fun _ => True.intro⟩
  case falsum =>
    refine ⟨False.elim,fun k => ?_⟩
    obtain ⟨_,_,e⟩ := P.point k
    exact e
  case mem s t =>
    cases s with
    | free _ => cases b.1
    | bound i =>
      cases t with
      | free _ => cases b.2
      | bound j =>
        change Q.mem (ρ.bound i) (ρ.bound j) ↔ _
        rw [h i,h j,atom]
        exact P.less (r i) (r j)
  case atom s impossible ts => exact False.elim (Nat.not_lt_zero _ impossible)
  case neg φ ih => exact (not_congr (ih b r ρ h)).trans (P.truth_neg r φ b).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih b.1 r ρ h) (jh b.2 r ρ h)).trans (P.binary r φ ψ b.1 b.2 And)
  case disj φ ψ ih jh =>
    exact (or_congr (ih b.1 r ρ h) (jh b.2 r ρ h)).trans (P.binary r φ ψ b.1 b.2 Or)
  case imp φ ψ ih jh =>
    exact (imp_congr (ih b.1 r ρ h) (jh b.2 r ρ h)).trans (P.binary r φ ψ b.1 b.2 (· → ·))
  case iff φ ψ ih jh =>
    exact (iff_congr (ih b.1 r ρ h) (jh b.2 r ρ h)).trans (P.binary r φ ψ b.1 b.2 Iff)
  case existsE φ ih =>
    rw [P.witness φ b r]
    have t (f : P.Rep) (j) : (ρ.push (F f)).bound j = F (P.prepend f r j) := by
      cases j using Fin.cases
      · rfl
      exact h _
    constructor
    · rintro ⟨x,k⟩
      obtain ⟨f,rfl⟩ := onto x
      exact ⟨f,(ih b _ _ (t f)).mp k⟩
    rintro ⟨f,k⟩
    exact ⟨F f,(ih b _ _ (t f)).mpr k⟩
  case forallE φ ih =>
    rw [P.universal φ b r]
    have t (f : P.Rep) (j) : (ρ.push (F f)).bound j = F (P.prepend f r j) := by
      cases j using Fin.cases
      · rfl
      exact h _
    constructor
    · exact fun k f => (ih b _ _ (t f)).mp (k (F f))
    intro k x
    obtain ⟨f,rfl⟩ := onto x
    exact (ih b _ _ (t f)).mpr (k f)

theorem los (φ : Formula 1 n) (b : φ.FreeClosed) (r : Fin n → P.Rep) (ρ : Env Q n)
    (h : ∀ j, ρ.bound j = F (r j)) :
    Formula.satisfies ρ φ ↔ P.Big (fun i => Formula.satisfies (P.sample r i) φ) :=
  (source_core_sat_l φ ρ).symm.trans
    ((P.los_pure F onto atom _ (source_core_closed_l φ b) r ρ h).trans
      (P.congr fun _ _ => source_core_sat_l φ _))

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

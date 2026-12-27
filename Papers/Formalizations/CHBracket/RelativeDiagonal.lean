import Formalizations.CHBracket.RelativeCollapse

/-!
# The elementary diagonal map

The truth equivalence is uniform in the formula and all parameters.
The corresponding function on universe sets is a graph in the
ambient model itself.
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

def ElementaryIn {M N : Structure.{1}} (e : M.Domain → N.Domain) : Prop :=
  ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env M n) (η : Env N n),
    (∀ j, η.bound j = e (ρ.bound j)) →
      (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

def CodedMap {A B : S.Domain}
    (e : {x // S.mem x A} → {x // S.mem x B}) (G : S.Domain) : Prop :=
  Fn0_d A B G ∧ ∀ x, Rd_entry_d x.val (e x).val G

theorem CodedMap.read {A B : S.Domain} {e : {x // S.mem x A} → {x // S.mem x B}}
    {G} (c : CodedMap (S := S) e G) (K : S.Models KP) (x) {y} (h : Rd_entry_d x.val y G) :
    (e x).val = y := (fn0_function_l K c.1).1.2 _ _ _ (c.2 x) h

set_predicate Diag_d / diag_m (I F π x y) in S :=
  ⟪∃ f ∈ F, (∀ i ∈ I, rd_entry0_sat_l(i,x,f)) ∧ rd_entry0_sat_l(f,y,π)⟫



namespace Power
variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
variable {n : ℕ}
theorem elementary : ElementaryIn (M := W.X) (N := V.X) V.j := by
  intro n φ b ρ η h
  let r := fun i => P.fixed (ρ.bound i)
  have read (i) (m : S.mem i P.I) :
      Formula.satisfies ρ φ ↔ Formula.satisfies (P.sample r i) φ :=
    Formula.closed_env_l φ b (funext fun j => (P.fixed_val _ m).symm)
  rw [V.los φ b r η h]
  constructor
  · exact fun u => P.all fun i m => (read _ m).mp u
  intro u
  obtain ⟨i,m,t⟩ := P.point u
  exact (read _ m).mpr t

theorem ext : Extensional V.X := by
  constructor
  exact fun _ _ h => Subtype.ext (W.zfc.1.eq_of_same_members _ _ ((same V.tr _ _).mpr h))

theorem theory : V.X.Models ZFCMinus := by
  refine ⟨V.ext,fun t m ν => ?_⟩
  exact (V.elementary t.formula t.freeClosed ⟨Fin.elim0,fun _ => W.K⟩ ⟨Fin.elim0,ν⟩
    (fun i => Fin.elim0 i)).mp (W.theory.2 t m (fun _ => W.K))

theorem diagonal (x : W.X.Domain) (y : S.Domain) :
    Diag_d (S := S) P.I P.functions V.π x.val y ↔ (V.j x).val = y := by
  constructor
  · rintro ⟨f,m,t,h⟩
    obtain ⟨v,rfl⟩ := P.realize m
    refine Eq.trans ((V.eq_iff (P.fixed x) v).mpr (P.all ?_)) (V.read v h)
    intro i b
    exact (P.fixed_val x b).trans (Subtype.ext (P.eval_eq (f := v) (t i b))).symm
  rintro rfl
  refine ⟨_,P.raw_mem (P.fixed x),fun i b => ?_,V.entry (P.fixed x)⟩
  have e := P.value (P.fixed x) b
  rwa [P.fixed_val x b] at e

theorem coded : ∃ G, CodedMap (S := S) (A := W.U) (B := V.U) V.j G := by
  have z := W.zf
  let I := kp_pair_l W.kp
  let A := W.U
  let B := V.U
  let Y := P.I
  let F := P.functions
  let G := V.π
  obtainₛ f, h, r := ⟪x ∈ A ↦ y ∈ B | diag_sat_l(Y,F,G,x,y)⟫ using I
  case bound =>
    intro x y m t
    exact ((V.diagonal ⟨_,m⟩ y).mp t) ▸ (V.j ⟨_,m⟩).property
  case total =>
    intro x m
    exact ⟨_,(V.diagonal ⟨_,m⟩ _).mpr rfl⟩
  case unique =>
    intro x m y z a b
    exact ((V.diagonal ⟨_,m⟩ y).mp a).symm.trans ((V.diagonal ⟨_,m⟩ z).mp b)
  exact ⟨_,fn0_of_function_l W.kp h,fun x =>
    (r _ _).mpr ⟨x.property,(V.diagonal x _).mpr rfl⟩⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

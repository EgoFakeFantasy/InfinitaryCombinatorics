import Formalizations.CHBracket.RelativeExtension

/-!
# Witnesses for Łoś's theorem over a source without Power Set

First choose a function on a large set. Then extend its graph
inside the source and evaluate the same formula on that set.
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

def prepend (x : P.Rep) (r : Fin n → P.Rep) : Fin (n+1) → P.Rep := Fin.cases x r

theorem sample_prepend (x : P.Rep) (r : Fin n → P.Rep) (i) :
    P.sample (P.prepend x r) i = (P.sample r i).push (P.val x i) := by
  unfold sample
  apply congrArg (fun b => (⟨b,fun _ => W.K⟩ : Env W.X (n+1)))
  funext j
  cases j using Fin.cases <;> rfl

theorem push_case (r : Fin n → P.Rep) (i) (x : W.X.Domain) :
    (P.sample r i).push x = (⟨Fin.cases x (P.sample r i).bound,fun _ => W.K⟩ : Env W.X (n+1)) := by
  apply congrArg (fun b => (⟨b,fun _ => W.K⟩ : Env W.X (n+1)))
  funext j
  cases j using Fin.cases <;> rfl

theorem witness (φ : Formula 0 (n+1)) (b : φ.FreeClosed) (r : Fin n → P.Rep) :
    P.Big (P.TrueAt r (.existsE φ)) ↔ ∃ f : P.Rep, P.Big (P.TrueAt (P.prepend f r) φ) := by
  constructor
  · rintro ⟨A,a,t⟩
    let Y : W.X.Domain := ⟨_,(P.internal _ a).1⟩
    let ρ := nu_parameter_env_l W.base r W.K
    let p := nu_witness_schema_m φ b
    have h (i) (m : W.X.mem i Y) : ∃ x, p.denote ρ i x := by
      have c := (P.internal _ a).2 _ m
      obtain ⟨x,u⟩ := t i.val m
      rw [P.push_case] at u
      exact ⟨_,(nu_witness_schema_sat_l W.base φ b r W.K i x).mpr
        ⟨_,fun j => P.eval_at (r j) i c,u⟩⟩
    obtain ⟨B,g,k,l⟩ := W.skolem p ρ Y h
    obtain ⟨f,e⟩ := P.extend k W.K
    refine ⟨f,A,a,fun i m => ?_⟩
    let j : W.X.Domain := ⟨_,W.down Y.property m⟩
    have s := e j ((P.internal _ a).2 _ m) m
    obtain ⟨v,d,z⟩ := (nu_witness_schema_sat_l W.base φ b r W.K j _).mp (l _ _ s)
    have q : (P.sample r i).bound = v := funext fun u => P.read_at (r u) (d u)
    subst v
    rw [TrueAt,sample_prepend,push_case]
    exact z
  rintro ⟨f,q⟩
  refine P.mono q fun i _ v => ⟨P.val f i,?_⟩
  rw [TrueAt,sample_prepend] at v
  exact v

theorem universal (φ : Formula 0 (n+1)) (b : φ.FreeClosed) (r : Fin n → P.Rep) :
    P.Big (P.TrueAt r (.forallE φ)) ↔ ∀ f : P.Rep, P.Big (P.TrueAt (P.prepend f r) φ) := by
  have u : P.Big (P.TrueAt r (.forallE φ)) ↔ ¬ P.Big (P.TrueAt r (.existsE (.neg φ))) := by
    rw [← P.truth_neg r (.existsE (.neg φ)) b]
    refine P.congr fun i _ => ?_
    change (∀ x, Definitional.Semantics.satisfies Semantics.interpretation
      ((P.sample r i).push x) φ) ↔ ¬ (∃ x, ¬ Definitional.Semantics.satisfies
        Semantics.interpretation ((P.sample r i).push x) φ)
    simp
  rw [u,P.witness (.neg φ) b r,not_exists]
  exact forall_congr' fun f => (not_congr (P.truth_neg (P.prepend f r) φ b)).trans not_not

end Index
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

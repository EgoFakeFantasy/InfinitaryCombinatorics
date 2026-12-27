import Formalizations.CHBracket.TransferEvaluation

/-!
# Reading the second failure table after σ

In the second model the cut parameter is κ₁ and the vertex parameter
is κ. Both stage and condition columns are moved, while the node
and selected-node sets are unchanged.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

namespace Lifted.Tables
variable {T : Lifted S κ w} (C : T.Tables)
variable {i j p q a b d e f r s x y : S.Domain}
open Transfer
variable {N E I D W A K H U V Z' : S.Domain}
namespace Pattern
variable {C : T.Tables} (t : C.Pattern b N E I D W)
    (c : T.Paint d) (sK : S.MemberSubset K d)
    (X : T.M₀.X.Domain)
    {g u z : S.Domain}

theorem later_seed (k : S.mem r T.κ₁) :
    denial.denote (image_env_l (T.A.sigma T.D) (t.laterEnv c sK))
      (T.A.secondPoint T.D) ⟨r,T.D.tr _ (T.A.first_in_second T.D) _ k⟩ ↔
      ¬ Transformed (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c r := by
  rw [denial_read T.M₂.ext]
  apply not_congr
  let a : T.M₂.X.Domain := ⟨r,T.D.tr _ (T.A.first_in_second T.D) _ k⟩
  have read (F : T.M₂.X.Domain) := T.M₂.cert
    (T.right.map (T.A.j T.W.K)) (T.right.map (T.A.j T.B)) (T.right.map (T.A.j T.R))
    (T.right.map (T.A.j T.L)) (T.right.map T.A.firstPoint) (T.right.map (T.A.j c.A))
    (T.right.map (T.A.j (c.param sK))) (T.right.map ⟨N,t.n⟩) (T.right.map ⟨E,t.emem⟩)
    (T.right.map ⟨I,t.imem⟩) (T.right.map ⟨D,t.dmem⟩) (T.right.map ⟨W,t.wmem⟩)
    (T.A.secondPoint T.D) a F
  have root : (T.right.map T.A.firstPoint).val = T.κ₁ := T.A.sigma_moves T.D
  have moved (F : T.M₂.X.Domain) :
      Cert_d (S := T.M₂.X)
        (T.right.map (T.A.j T.W.K)) (T.right.map (T.A.j T.B)) (T.right.map (T.A.j T.R))
        (T.right.map (T.A.j T.L)) (T.right.map T.A.firstPoint) (T.right.map (T.A.j c.A))
        (T.right.map (T.A.j (c.param sK))) (T.right.map ⟨N,t.n⟩) (T.right.map ⟨E,t.emem⟩)
        (T.right.map ⟨I,t.imem⟩) (T.right.map ⟨D,t.dmem⟩) (T.right.map ⟨W,t.wmem⟩)
        (T.A.secondPoint T.D) a F ↔
        Cert_d (S := S) T.κ₂ T.second.B T.second.R T.second.L T.κ₁ c.second K
          N (T.σ E) (T.σ I) (T.σ D) W κ r F.val := by
    refine (read F).trans ?_
    rw [T.right_j,T.right_j,T.right_j,T.right_j,T.right_j,T.right_j,root,c.param₂ sK,
      T.σ_val,T.σ_val,T.σ_val,T.σ_val,T.σ_val]
    simp only [t.nfix,t.wfix]
    rfl
  constructor
  · rintro ⟨F,f⟩
    exact ⟨F.val,F.property,(moved F).mp f⟩
  rintro ⟨F,v,f⟩
  exact ⟨⟨F,v⟩,(moved ⟨F,v⟩).mpr f⟩

include t sK in
theorem apply_transfer (hg : T.ground.Has g)
    (clash : ∀ r, S.mem r T.κ₁ → Trial_d (S := S) T.first.B T.first.R (T.A.j X).val g κ r →
      Transformed (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c r) :
    ∃ L, S.mem L T.W.D ∧ S.MemberSubset L κ ∧
      ∀ i, S.mem i L → ∀ u, Trial_d (S := S) T.ground.B T.ground.R X.val g i u →
        Success (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c i u := by
  obtain ⟨L,l,h⟩ := T.A.test_transfer T.D prior (firstEnv X hg) denial (t.laterEnv c sK) (by
    rintro r k ⟨a,b⟩
    exact (t.later_seed c sK k).mp b (clash r k ((first_seed X hg k).mp a)))
  refine ⟨L,l,fun i m => ((h i).mp m).1,?_⟩
  intro i m u y
  obtain ⟨v,n⟩ := (h i).mp m
  have o := T.ground.small y.1
  by_contra q
  exact n ⟨v,u,o,(first_read X hg v o).mpr y,(t.later_read c sK v o).mpr q⟩

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

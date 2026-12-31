import Formalizations.CHBracket.TransferSchemas
import Formalizations.CHBracket.ColorSeed
import Formalizations.CHBracket.TransferAbsolute
import Formalizations.CHBracket.TransferPattern

/-!
# Evaluating the two tables at the two seeds

The original root condition and the palette restriction stay fixed.
The stage and condition columns of the assignment pattern are sent
through σ. The collision itself occupies the first copy.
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

def firstEnv (hg : T.ground.Has g) : Env T.M₀.X 4 :=
  ⟨![T.B,T.R,X,⟨g,T.W.small (T.ground.small hg)⟩],fun _ => T.B⟩

include t sK in
def laterEnv : Env T.M₁.X 12 :=
  ⟨![T.A.j T.W.K,T.A.j T.B,T.A.j T.R,T.A.j T.L,T.A.firstPoint,T.A.j c.A,
    T.A.j (c.param sK),⟨N,t.n⟩,⟨E,t.emem⟩,⟨I,t.imem⟩,⟨D,t.dmem⟩,⟨W,t.wmem⟩],
    fun _ => T.A.firstPoint⟩

theorem first_read (hg : T.ground.Has g) (j : S.mem z κ) (k : S.mem u κ) :
    prior.denote (firstEnv X hg) ⟨z,T.W.small j⟩ ⟨u,T.W.small k⟩ ↔
      Trial_d (S := S) T.ground.B T.ground.R X.val g z u :=
  (prior_read T.M₀.ext _ _ _).trans
    (T.M₀.trial T.B T.R X ⟨_,T.W.small (T.ground.small hg)⟩ ⟨_,T.W.small j⟩ ⟨_,T.W.small k⟩)

theorem first_seed (hg : T.ground.Has g) (k : S.mem r T.κ₁) :
    prior.denote (image_env_l T.A.j (firstEnv X hg)) T.A.firstPoint ⟨r,T.A.image_down k⟩ ↔
      Trial_d (S := S) T.first.B T.first.R (T.A.j X).val g κ r := by
  let a : T.M₀.X.Domain := ⟨_,T.W.small (T.ground.small hg)⟩
  have f := T.M₁.trial (T.A.j T.B) (T.A.j T.R) (T.A.j X) (T.A.j a) T.A.firstPoint
    ⟨r,T.A.image_down k⟩
  have e : (T.A.j a).val = g := T.A.fixes (T.ground.small hg)
  rw [e] at f
  exact (prior_read T.M₁.ext _ _ _).trans f

def Success (z u : S.Domain) :=
  ∃ F, S.mem F T.A.U ∧ Cert_d (S := S) T.κ₁ T.first.B T.first.R T.first.L κ c.first K
    N E I D W z u F

def Transformed (r : S.Domain) :=
  ∃ F, S.mem F T.D.U ∧ Cert_d (S := S) T.κ₂ T.second.B T.second.R T.second.L T.κ₁
    c.second K N (T.σ E) (T.σ I) (T.σ D) W κ r F

theorem later_read (j : S.mem z κ) (k : S.mem u κ) :
    denial.denote (t.laterEnv c sK)
      ⟨z,T.A.tr _ T.A.contains _ j⟩ ⟨u,T.A.tr _ T.A.contains _ k⟩ ↔
      ¬ Success (N := N) (E := E) (I := I) (D := D) (W := W) (K := K) c z u := by
  rw [denial_read T.M₁.ext]
  apply not_congr
  let x : T.M₁.X.Domain := ⟨z,T.A.tr _ T.A.contains _ j⟩
  let y : T.M₁.X.Domain := ⟨u,T.A.tr _ T.A.contains _ k⟩
  have read F := T.M₁.cert (T.A.j T.W.K) (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
    T.A.firstPoint (T.A.j c.A) (T.A.j (c.param sK)) ⟨N,t.n⟩ ⟨E,t.emem⟩ ⟨I,t.imem⟩
    ⟨D,t.dmem⟩ ⟨W,t.wmem⟩ x y F
  constructor
  · rintro ⟨F,f⟩
    have l := (read F).mp f
    rw [c.param₁ sK] at l
    exact ⟨F.val,F.property,l⟩
  rintro ⟨F,v,f⟩
  refine ⟨⟨F,v⟩,(read ⟨F,v⟩).mpr ?_⟩
  rw [c.param₁ sK]
  exact f

end Pattern
end Lifted.Tables
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

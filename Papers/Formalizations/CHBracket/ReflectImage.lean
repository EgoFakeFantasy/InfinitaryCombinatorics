import Formalizations.CHBracket.ReflectGround
import Formalizations.CHBracket.LiftedFiltration
import Formalizations.CHBracket.ReflectAbsolute

/-!
# Failure in the first image at the critical point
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

namespace Lifted
variable (T : Lifted S κ w) {i j p q r a b c : S.Domain}
open Cuts.Reflection Palette
variable {g s X Y L : S.Domain} {F A : T.M₀.X.Domain}
  {G : S.Domain → Prop}

theorem seed_large (l : S.mem L T.W.D) :
    S.mem κ (T.A.j ⟨_,(T.W.internal _ l).1⟩).val := by
  let U : T.W.X.Domain := ⟨L,(T.W.internal _ l).1⟩
  have h : S.mem (T.A.value T.W.single.identity) (T.A.j U).val := by
    apply (T.A.mem_iff _ (T.W.single.fixed U)).mpr
    refine ⟨L,l,fun i m => ?_⟩
    have k := (T.W.internal _ l).2 _ m
    dsimp only
    rw [T.W.single.fixed_val _ k]
    change S.mem (T.W.single.val T.W.single.identity i).val L
    rwa [T.W.single.id_val k]
  rwa [T.A.seed] at h

theorem small_ground (p : S.mem q κ) (m : T.first.Has q) : T.ground.Has q := by
  have e := T.A.j_mem ⟨_,T.W.small p⟩ T.B
  rw [T.A.fixes p] at e
  exact e.mp m

theorem fixed_entry (p : S.mem r κ) (q : S.mem i κ) :
    Rd_entry_d r i F.val ↔ Rd_entry_d r i (T.A.j F).val := by
  have v := T.j₁.entry ⟨_,T.W.small p⟩ ⟨_,T.W.small q⟩ F
  change Rd_entry_d r i F.val ↔
    Rd_entry_d (T.A.j ⟨_,T.W.small p⟩).val (T.A.j ⟨_,T.W.small q⟩).val (T.A.j F).val at v
  rwa [T.A.fixes p,T.A.fixes q] at v

theorem failure_image (l : S.mem L T.W.D) (x : S.mem X κ) (y : S.mem Y κ)
    (m : T.ground.Has g)
    (u : Failure_d (S := S) T.ground.B T.ground.R L X Y F.val A.val g) :
    ∀ v, T.first.Has v → T.first.Le v g → ∃ p, T.first.Has p ∧ T.first.Le p v ∧
      Refusal_d (S := S) T.first.B T.first.R X Y (T.A.j F).val (T.A.j A).val κ p := by
  let W : T.W.X.Domain := ⟨L,(T.W.internal _ l).1⟩
  have k := T.ground.small m
  have h := (T.j₁.failure T.B T.R W ⟨_,T.W.small x⟩ ⟨_,T.W.small y⟩ F A
    ⟨_,T.W.small k⟩).mp u κ (T.seed_large l)
  change ∀ v, T.first.Has v → T.first.Le v (T.A.j ⟨_,T.W.small k⟩).val →
    ∃ p, T.first.Has p ∧ T.first.Le p v ∧ Refusal_d (S := S) T.first.B T.first.R
      (T.A.j ⟨_,T.W.small x⟩).val (T.A.j ⟨_,T.W.small y⟩).val (T.A.j F).val (T.A.j A).val κ p at h
  rwa [T.A.fixes k,T.A.fixes x,T.A.fixes y] at h

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

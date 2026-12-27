import Formalizations.CHBracket.LiftedFiltration

/-!
# Agreement of the two critical cuts with the preceding posets

The first cut uses j. The second uses k, fixing every ordinal below
the first image. No claim of external regularity of the first image
is needed.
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

include T in
theorem ne_of (h : S.mem i j) : i ≠ j := fun e => KP.mem_irrefl_d T.W.kp j (e ▸ h)

theorem ne : κ ≠ T.κ₁ := fun e => KP.mem_irrefl_d T.W.kp _ (e ▸ T.move : S.mem T.κ₁ T.κ₁)
theorem ne₂ : T.κ₁ ≠ T.κ₂ := fun e => KP.mem_irrefl_d T.W.kp _ (e ▸ T.move₂ : S.mem T.κ₂ T.κ₂)

theorem lower (p : S.Domain) : T.ground.Has p ↔ T.first.Level κ p :=
  (T.j₁.exact_cut T.fix₁ T.laws T.W.ord T.move T.wk T.tall T.support₁ p).trans
    (T.first.location T.ne).symm

theorem upper (p : S.Domain) : T.first.Has p ↔ T.second.Level T.κ₁ p := by
  have mv : S.mem T.κ₁ (T.left.map (T.A.j T.W.K)).val := T.A.k_moves T.D
  have u : Support_d (S := S) w (T.left.map (T.A.j T.W.K)).val
      (T.left.map (T.A.j T.B)).val (T.left.map (T.A.j T.L)).val := by
    rw [T.left_j,T.left_j,T.left_j]
    exact T.support₂
  have a := T.left.exact_cut T.fix₂ T.first.laws T.first.ord mv
    (T.first.ord.transitive _ T.move _ T.wk) T.height₁ u p
  rw [T.left_j,T.left_j] at a
  exact a.trans (T.second.location T.ne₂).symm

theorem lower_order (hp : T.ground.Has p) (hq : T.ground.Has q) :
    T.ground.Le p q ↔ T.first.Le p q :=
  T.j₁.edge T.fix₁ (T.ground.small hp) (T.ground.small hq) T.R

theorem upper_order (hp : T.first.Has p) (hq : T.first.Has q) :
    T.first.Le p q ↔ T.second.Le p q := by
  have e := T.left.edge T.fix₂ (T.first.small hp) (T.first.small hq) (T.A.j T.R)
  rw [T.left_j] at e
  exact e

theorem lower_level (hi : S.mem i κ) : T.ground.Level i p ↔ T.first.Level i p := by
  have a : i ≠ κ := fun e => KP.mem_irrefl_d T.W.kp κ (e ▸ hi)
  have b : i ≠ T.κ₁ := T.ne_of (T.first.ord.transitive _ T.move _ hi)
  rw [T.ground.location a,T.first.location b]
  exact T.j₁.short T.fix₁ T.laws T.W.ord hi

theorem upper_level (hi : S.mem i T.κ₁) : T.first.Level i p ↔ T.second.Level i p := by
  have a : i ≠ T.κ₁ := fun e => KP.mem_irrefl_d T.W.kp T.κ₁ (e ▸ hi)
  have b : i ≠ T.κ₂ := T.ne_of (T.second.ord.transitive _ T.move₂ _ hi)
  rw [T.first.location a,T.second.location b]
  have e := T.left.short T.fix₂ T.first.laws T.first.ord (p := p) hi
  rw [T.left_j,T.left_j] at e
  exact e

theorem on_first (hp : T.first.Has p) : T.second.Has p := ((T.upper _).mp hp).1
theorem on_ground (hp : T.ground.Has p) : T.first.Has p := ((T.lower _).mp hp).1

theorem root_small (t : T.first.Cut κ p a) : S.mem a κ :=
  T.ground.small ((T.lower _).mpr t.1)

theorem old_cut (hi : S.mem i T.κ₁) (hp : T.first.Has p) (a' : T.first.Cut i p a) :
    T.second.Cut i p a := by
  have m : i ≠ T.κ₁ := fun e => KP.mem_irrefl_d T.W.kp T.κ₁ (e ▸ hi)
  have n : i ≠ T.κ₂ := T.ne_of (T.second.ord.transitive _ T.move₂ _ hi)
  have u := (T.left.project (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
    ⟨i,T.A.image_down hi⟩ ⟨p,T.A.image_down (T.first.small hp)⟩
      ⟨a,T.A.image_down (T.first.small a'.1.1)⟩).mp ((T.first.proper_cut m).mp a')
  rw [T.left_j,T.left_j,T.left_j,T.fix₂ _ hi,T.fix₂ _ (T.first.small hp),
    T.fix₂ _ (T.first.small a'.1.1)] at u
  exact (T.second.proper_cut n).mpr u

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

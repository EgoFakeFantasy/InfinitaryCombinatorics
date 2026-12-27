import Formalizations.CHBracket.LiftedCuts

/-!
# The other copy of the first forcing

Only the restriction to the first ultrapower is used. In the second
forcing the σ-image has exactly its old root at the first image of κ.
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

def σ (x : S.Domain) : S.Domain :=
  if h : S.mem x T.A.U then (T.right.map ⟨x,h⟩).val else x

theorem graph : ∃ F, Fn0_d T.A.U T.D.U F ∧
    ∀ x, S.mem x T.A.U → ∀ y, Rd_entry_d x y F ↔ T.σ x = y := by
  obtain ⟨F,t⟩ := T.W.right.coded T.A T.D
  refine ⟨F,t.1,fun x m y => ?_⟩
  rw [σ,dite_eq_left m]
  exact ⟨fun h => t.read T.W.kp ⟨x,m⟩ h,fun e => e ▸ t.2 ⟨x,m⟩⟩

theorem σ_val (x : T.M₁.X.Domain) : (T.right.map x).val = T.σ x.val := by
  rw [σ,dite_eq_left x.property]
theorem σ_root : T.σ κ = T.κ₁ :=
  (T.σ_val T.A.firstPoint).symm.trans (T.A.sigma_moves T.D)
theorem σ_last : T.σ T.κ₁ = T.κ₂ :=
  (T.σ_val (T.A.j T.W.K)).symm.trans (congrArg Subtype.val (T.right_j T.W.K))
theorem σ_fix (h : S.mem i κ) : T.σ i = i :=
  (T.σ_val ⟨_,T.A.tr _ T.A.contains _ h⟩).symm.trans (T.fix_right _ h)

theorem inside (v : T.first.Valid i) : S.mem i T.A.U :=
  v.elim (fun e => e.symm ▸ (T.A.j T.W.K).property) T.A.image_down

theorem σ_mem (u : T.first.Valid i) (v : T.first.Valid j) :
    S.mem i j ↔ S.mem (T.σ i) (T.σ j) := by
  have g := T.right.mem ⟨_,T.inside u⟩ ⟨_,T.inside v⟩
  rw [T.σ_val,T.σ_val] at g
  exact g

theorem σ_valid (v : T.first.Valid i) : T.second.Valid (T.σ i) := by
  rcases v with e|h
  · exact .inl ((congrArg T.σ e).trans T.σ_last)
  have g := (T.σ_mem (.inr h) (j := T.κ₁) (.inl rfl)).mp h
  rw [T.σ_last] at g
  exact .inr g

theorem σ_condition (m : T.first.Has p) : T.second.Has (T.σ p) := by
  have g := (T.right.mem ⟨_,T.A.image_down (T.first.small m)⟩ (T.A.j T.B)).mp m
  rw [T.right_j,T.σ_val] at g
  exact g

theorem σ_order (hp : T.first.Has p) (hq : T.first.Has q) :
    T.first.Le p q ↔ T.second.Le (T.σ p) (T.σ q) := by
  have e := T.right.entry ⟨_,T.A.image_down (T.first.small hp)⟩
    ⟨_,T.A.image_down (T.first.small hq)⟩ (T.A.j T.R)
  rw [T.right_j,T.σ_val,T.σ_val] at e
  exact e

theorem σ_cut (v : T.first.Valid i) (hp : T.first.Has p) (t : T.first.Cut i p a) :
    T.second.Cut (T.σ i) (T.σ p) (T.σ a) := by
  rcases v with e|h
  · have eq := T.first.unique t (T.first.self (e.symm ▸ T.first.total hp))
    rw [eq,e]
    change T.second.Cut (T.σ T.κ₁) _ _
    rw [T.σ_last]
    exact T.second.self (T.second.total (T.σ_condition hp))
  have n := (T.σ_mem (.inr h) (j := T.κ₁) (.inl rfl)).mp h
  rw [T.σ_last] at n
  have u := (T.right.project (T.A.j T.B) (T.A.j T.R) (T.A.j T.L)
    ⟨i,T.A.image_down h⟩ ⟨p,T.A.image_down (T.first.small hp)⟩
      ⟨a,T.A.image_down (T.first.small t.1.1)⟩).mp ((T.first.proper_cut (T.ne_of h)).mp t)
  rw [T.right_j,T.right_j,T.right_j,T.σ_val,T.σ_val,T.σ_val] at u
  exact (T.second.proper_cut (T.ne_of n)).mpr u

theorem σ_level (v : T.first.Valid i) (t : T.first.Level i p) :
    T.second.Level (T.σ i) (T.σ p) := (T.σ_cut v t.1 (T.first.self t)).1

theorem σ_restrict (hp : T.first.Has p) (t : T.first.Cut κ p a) :
    T.second.Cut T.κ₁ (T.σ p) a := by
  have e := T.σ_cut (.inr T.move) hp t
  rwa [T.σ_root,T.σ_fix (T.root_small t)] at e

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end

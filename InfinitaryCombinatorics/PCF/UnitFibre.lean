import InfinitaryCombinatorics.PCF.WidthTcf

/-!
# Projection over extensions that need not split
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {U : Ideal X} {E : Set I} {D : I → Ideal X}
  {π : X → I} {g : X → ℕ} {M : I → ℕ} {τ : Cardinal.{u}}
  {A : I × ℕ → Cardinal.{u}} {B : ℕ → X → Cardinal.{u}}
  {s : ∀ i r, Point (A (i,r)) → Section (B r)}

/-- Discard the auxiliary zero coordinate using an explicit
cofinal map of products. No progressivity assumption is needed. -/
theorem SplitLaw.extension_iff (w : SplitLaw J D E π)
    {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    (hu : U.IsProper) (hle : (J.fubini D).Le U)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ x, (b x).IsRegular)
    (ht : ∀ i ∈ E, HasTrueCofinality (frame b (D i)) (length (a i))) :
    HasTrueCofinality (frame a (U.pushforward π)) (length τ) ↔
    HasTrueCofinality (frame b U) (length τ) := by
  let a' (p : I × ℕ) := a p.1
  let Y := U.pushforward fun x => (π x,(0 : ℕ))
  let Φ (s : Section a) : Section a' := fun p => s p.1
  have hm : SplitOrder (U.pushforward π) Y a a' Φ := by
    refine ⟨fun _ _ => Iff.rfl,fun z => ?_⟩
    have hz (i : I) : ∃ y : Point (a i), z (i,0) < y := by
      letI := Cardinal.noMaxOrder (ha i).aleph0_le
      exact exists_gt (α := Point (a i)) _
    choose y hy using hz
    exact ⟨y,U.eventually_of_forall fun x => hy (π x)⟩
  exact (hm.tcf (hu.pushforward _) (hu.pushforward _) ha (fun p => ha p.1)).trans
    (w.width_tcf (A := a') (B := fun _ => b) (g := fun _ => 0) (M := fun _ => 0)
      hu hle (U.eventually_of_forall fun _ => le_rfl) (fun p => ha p.1)
      (fun _ => hb) (fun i hi _ => ht i hi))

end InfinitaryCombinatorics.PCF

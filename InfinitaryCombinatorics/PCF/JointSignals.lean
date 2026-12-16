import InfinitaryCombinatorics.PCF.JointPositive

/-!
# Full-width localization of unrestricted readings plus prescribed large sets
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

/-- The large sets are arbitrary additional demands on the same indices.
The low marker need only exist in the relevant positive generator. -/
theorem joint_signal_lift (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t) (hB : JechSystem a B)
    (hD : D.IsUltrafilterDual) (hu : ∀ j x, (F j x).IsUltrafilterDual)
    (hm : ∀ j, ∃ i ∈ B (b j), a i < b j) (hR : ∀ j, D.Eventually (R j))
    (ht : ∀ j, HasTrueCofinality (frame a (D.fubini (F j))) (length (b j))) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, U.Eventually (fun y => e y ∈ R j) ∧
        HasTrueCofinality (frame a (U.fubini fun y => F j (e y))) (length (b j)) := by
  choose i hi hl using hm
  let Z (j) := {x ∈ R j | (F j x).Eventually (B (b j))}
  let W (j) := gateSignal (F j) (Z j) (i j)
  have hprog (t) := ha.trans_lt (hp t)
  have hv (j) : D.Eventually (Z j) := D.eventually_and (hR j)
    (((hB.readout_iff hr hprog hprog (hD.fubini (F j) (hu j)).1 id).mp (ht j)).1)
  have hw (j) : HasTrueCofinality (frame a (D.fubini (W j))) (length (b j)) := by
    rw [show D.fubini (W j) = D.fubini (F j) from gateSignal.restrict_sum _ _ _ (hv j)]
    exact ht j
  obtain ⟨Y,e,U,hY,hU,h⟩ := JointPositive.compress (F := W) hk hj ha hr hp hB hD
    (fun j => gateSignal.ultra (hu j) _ _)
    (fun j => gateSignal.positive (hi j) (fun _ hx => hx.2)) hw
  refine ⟨Y,e,U,hY,hU,fun j => ?_⟩
  obtain ⟨hz,hh⟩ := gateSignal.recover (e := e) (Z := Z j) hr hprog hB (hu j) hU (hl j) (h j)
  exact ⟨U.eventually_mono hz fun _ hy => hy.1,hh⟩

end InfinitaryCombinatorics.PCF

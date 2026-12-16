import InfinitaryCombinatorics.PCF.LowSignalRecovery

/-!
# Saturating a full-width collection of positive tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {A X Y J : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {κ τ : Cardinal.{u}} {D : Ideal X} {U : Ideal Y} {V : X → Ideal A} {x : X} {i : A}
  {Z : Set X} {e : Y → X} {F : J → X → Ideal A} {R : J → Set X} {b : J → Cardinal.{u}}

theorem JointPositive.compress (hk : ℵ₀ ≤ κ) (hj : #J ≤ κ) (ha : #A ≤ κ)
    (hr : ∀ t, (a t).IsRegular) (hp : ∀ t, κ < a t) (hB : JechSystem a B)
    (hD : D.IsUltrafilterDual) (hu : ∀ j x, (F j x).IsUltrafilterDual)
    (hg : ∀ j x, (F j x).Eventually (B (b j)))
    (ht : ∀ j, HasTrueCofinality (frame a (D.fubini (F j))) (length (b j))) :
    ∃ (Y : Type u) (e : Y → X) (U : Ideal Y),
      #Y ≤ κ ∧ U.IsUltrafilterDual ∧
      ∀ j, HasTrueCofinality (frame a (U.fubini fun y => F j (e y))) (length (b j)) := by
  let L := {S : Set X // D.Eventually S}
  let l₀ : L := ⟨Set.univ,D.eventually_of_forall fun _ => trivial⟩
  letI : Nonempty L := ⟨l₀⟩
  have hn (l : L) : l.val.Nonempty := by
    by_contra he
    exact hD.1.not_eventually_of_forall_not (fun x hx => he ⟨x,hx⟩) l.property
  have hd (l m : L) : ∃ r : L, r.val ⊆ l.val ∩ m.val :=
    ⟨⟨l.val ∩ m.val,D.eventually_and l.property m.property⟩,Subset.rfl⟩
  have hprog (t) := ha.trans_lt (hp t)
  have hl (j) (ν) (hv : ν < b j) : ∃ l : L, ∀ x ∈ l.val, (F j x).Small (B ν) := by
    have hh := ((hB.readout_iff hr hprog hprog (hD.fubini (F j) (hu j)).1 id).mp (ht j)).2 _ hv
    refine ⟨⟨{x | (F j x).Small (B ν)},?_⟩,fun _ h' => h'⟩
    change D.Eventually fun x => (F j x).Eventually (fun t => t ∉ B ν) at hh
    exact D.eventually_mono hh fun x hx => (F j x).subset_small hx fun _ hi hn => hn hi
  obtain ⟨Y,e,U,hY,hU,_,h⟩ := sized_joint_localization (S := fun l : L => l.val)
    (T := fun _ : J => univ) hn hd hk hj (fun _ => (mk_set_le _).trans ha) hr hp hprog hB
    hu (fun j x => (F j x).eventually_of_forall fun _ => trivial) hg hl l₀
  exact ⟨Y,e,U,hY,hU,h⟩

end InfinitaryCombinatorics.PCF
